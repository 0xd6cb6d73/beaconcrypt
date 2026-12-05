-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRouteWithholding

/-! The approved world-free span condition preserves the entire original root/both-lineage event under the selected prefix. Target-key exclusion remains a separate conjunct for the SAME selected key. Concrete record selectors discharge the condition internally. -/
open CoreModels Aeneas OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (chainAt)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
open CtxRomAuth
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

/-- Coordinator1236: a PURE condition on the event functions. Every concrete endpoint proves this internally. -/
def SpanFits {R : Type} (ok : R → Bool) (span : Direction → R → Nat)
    (d : Direction) (p : Nat) : Prop :=
  ∀ r, ok r = true → span d r ≤ p + 1

/-- Root and BOTH protected lineages are preserved; the selected lineage only needs the approved event-side span bound. The other lineage is unrestricted. -/
theorem event_truncate_eq {R : Type} (source : FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (ok : R → Bool) (span : Direction → R → Nat)
    (cands : R → List RootOutput) (d : Direction) (p : Nat)
    (fits : SpanFits ok span d p) (r : R) :
    CellService.event source (truncate d p world) ok span cands r =
      CellService.event source world ok span cands r := by
  classical
  by_cases accepted : ok r = true
  · have chains : ∀ other i, i < span other r →
        chainAt source ((truncate d p world).start other) ((truncate d p world).cells other) i =
          chainAt source (world.start other) (world.cells other) i := by
      intro other i before
      by_cases same : other = d
      · subst other
        exact event_truncate source world d p i (by have := fits r accepted; omega)
      · exact truncate_other_chain source world d other p i same
    have bad : ((truncate d p world).root ∈ cands r ∨
        ∃ other, ∃ i < span other r,
          chainAt source ((truncate d p world).start other) ((truncate d p world).cells other) i ∈ cands r) ↔
        (world.root ∈ cands r ∨ ∃ other, ∃ i < span other r,
          chainAt source (world.start other) (world.cells other) i ∈ cands r) := by
      constructor
      · rintro (root | ⟨other, i, before, member⟩)
        · exact Or.inl root
        · exact Or.inr ⟨other, i, before, (chains other i before) ▸ member⟩
      · rintro (root | ⟨other, i, before, member⟩)
        · exact Or.inl root
        · exact Or.inr ⟨other, i, before, (chains other i before).symm ▸ member⟩
    unfold CellService.event RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event
    simp only [bad]
  · have rejected : ok r = false := Bool.eq_false_iff.mpr accepted
    simp only [CellService.event, RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event, rejected, Bool.false_and]

open Classical in
/-- The World-free result wrapper evaluates the ORIGINAL event on its retained World, with the actual target-position selector. Startup None is false. -/
noncomputable def decisionOf {A U : Type} (source : FixedHkdfSha512NoSaltSource)
    (ok : RegistrationNativeExperiment.Public → A × U → Bool)
    (span : RegistrationNativeExperiment.Public → Direction → A × U → Nat)
    (cands : RegistrationNativeExperiment.Public → A × U → List RootOutput)
    (tpos : RegistrationNativeExperiment.Public → A × U → Option (Direction × Nat))
    (d : Direction) (p : Nat) :
    Option ((RegistrationNativeExperiment.Public × (A × U)) × CellService.World) → Bool
  | none => false
  | some ((publication, result), world) => CellService.event source world
      (fun value => ok publication value && decide (tpos publication value = some (d, p)))
      (span publication) (cands publication) result

/-- The SAME complete final disclosed list; None contributes no candidates. -/
def candsOf {A U : Type} (cands : RegistrationNativeExperiment.Public → A × U → List RootOutput) :
    Option ((RegistrationNativeExperiment.Public × (A × U)) × CellService.World) → List RootOutput
  | none => []
  | some ((publication, result), _) => cands publication result

/-- The fixed-World event including target-key exclusion is EXACTLY the retained truncated-World decision plus exclusion of the SAME full-World selected key. No event gate is dropped. -/
theorem eventK_truncate {A U : Type} {I KemSK : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (world : CellService.World)
    (ok : RegistrationNativeExperiment.Public → A × U → Bool)
    (span : RegistrationNativeExperiment.Public → Direction → A × U → Nat)
    (cands : RegistrationNativeExperiment.Public → A × U → List RootOutput)
    (tpos : RegistrationNativeExperiment.Public → A × U → Option (Direction × Nat))
    (d : Direction) (p : Nat) (fits : ∀ publication, SpanFits (ok publication) (span publication) d p)
    (r : Option (RegistrationNativeExperiment.Public × (A × U))) :
    StartupWithholding.eventK (setup := setup) (world := world) (ok := ok) (cands := cands)
      (direction := d) (ordinal := p) span tpos r =
      (decisionOf setup.source ok span cands tpos d p (r.map fun point => (point, truncate d p world)) &&
        !decide (CellService.keyAt setup.source world (d, p) ∈ candsOf cands (r.map fun point => (point, truncate d p world)))) := by
  classical
  cases r with
  | none => simp only [StartupWithholding.eventK, Option.map_none, decisionOf, Bool.false_and]
  | some point =>
    rcases point with ⟨publication, result⟩
    by_cases selected : tpos publication result = some (d, p)
    · have actual := event_truncate_eq setup.source world
        (fun value => ok publication value && decide (tpos publication value = some (d, p)))
        (span publication) (cands publication) d p
        (fun value accepted => fits publication value (Bool.and_eq_true_iff.mp accepted).1) result
      simp only [StartupWithholding.eventK, CellService.eventK, CellService.keyFree, selected,
        Option.map_some, decisionOf, candsOf]
      rw [actual]
      rfl
    · simp only [StartupWithholding.eventK, CellService.eventK, CellService.event, RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event, selected,
        decide_false, Bool.and_false, Bool.false_and, Option.map_some, decisionOf]

theorem record_span_fits {A KemSK : Type} {source : RegistrationNativeMldsa.Source}
    (crypto : Pqxdh.Crypto) (budget : PqxdhDeploymentInterface.Budget)
    (gate : A × StateG CellService.Handle source KemSK → Bool) (d : Direction) (p : Nat) :
    SpanFits (fun result => gate result && decide
      (RecordEvent.position crypto budget result = some (d, p)))
      (RecordEvent.span crypto budget) d p := by
  classical
  intro result accepted
  have position := (Bool.and_eq_true_iff.mp accepted).2
  simp only [decide_eq_true_eq] at position
  cases chosen : RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.selectionH crypto budget
      (result.1, result.2.ledger) result.2 with
  | none => simp [RecordEvent.position, chosen] at position
  | some selected =>
    simp only [RecordEvent.position, chosen, Option.map_some, Option.some.injEq, Prod.mk.injEq] at position
    rcases position with ⟨direction, ordinal⟩
    simp only [RecordEvent.span, chosen,
      RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.directionSpan, direction, ordinal, ite_true, Nat.le_refl]

#guard_full_output_values event_truncate_eq includes [event_truncate, truncate_other_chain]
#guard_full_output_values decisionOf includes [RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.event]
#guard_full_output_values eventK_truncate includes [event_truncate_eq]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.SpanFits' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.SpanFits
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.event_truncate_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.event_truncate_eq
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.decisionOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.decisionOf
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.candsOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.candsOf
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.eventK_truncate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.eventK_truncate
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.record_span_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.record_span_fits
