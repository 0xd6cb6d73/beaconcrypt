-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopEndpoints
/-! The first-cell game identities instantiate the original six-term core loss. Candidate counts are transported through the unchanged observer; later actual-client specialization supplies their source-derived bound. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open PqxdhOrderedChainHybrids RawCtxSelectedParentEntry
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (World impl game)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {ι : Type} {Other : OracleSpec ι} {Result : Type}

/-- A local supported candidate count is preserved by the exact target-free observer. -/
theorem observed_bounded (source : FixedHkdfSha512NoSaltSource) (direction : Direction)
    (other : QueryImpl Other ProbComp) (work : OracleComp
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + Other) Result)
    (stop : Direction → Nat) (span : Direction → Result → Nat)
    (cands : Result → List RootOutput) (qCand : Nat)
    (bounded : ∀ world result, result ∈ support (simulateQ (impl source world stop + other) work) →
      (cands result).length ≤ qCand) :
    ∀ context child result, result ∈ support (observed source direction other work stop context child) →
      (hiddenCands direction span cands result).length ≤ qCand := by
  intro context child result supported
  obtain ⟨value, reached, same⟩ := mem_support_map_peel
    (fun value => (value, observedWorld direction context.1 child))
    (simulateQ (impl source (observedWorld direction context.1 child) stop + other) work) supported
  subst result
  exact (hiddenCands_length direction span cands _).trans (bounded _ value reached)

/-- The unchanged six-term first-cell loss at the actual discarded-parent sampler and two core observers. -/
noncomputable def coreLoss (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (direction : Direction) (other : QueryImpl Other ProbComp) (work : OracleComp
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + Other) Result)
    (stop : Direction → Nat) (ok : Result → Bool) (span : Direction → Result → Nat)
    (cands : Result → List RootOutput) (opposite qCand : Nat) : ℝ :=
  let observe := observed source direction other work stop
  let accept := restOk source direction ok span cands
  let candidates := hiddenCands direction span cands
  let sample := sampleContext opposite
  RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.extractLoss hmac sample parentAddress
      (RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.observer observe accept) +
    RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.hmacLoss hmac sample parentAddress
      (RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.observer observe accept) +
    RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.extractLoss hmac sample parentAddress
      (RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.tester source observe candidates) +
    RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.hmacLoss hmac sample parentAddress
      (RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.tester source observe candidates) +
    (2 ^ 352 : ℝ)⁻¹ + (qCand : ℝ) / (2 ^ 256 : ℝ)

/-- The local first-cell instance of the accepted six-term theorem, before actual-client resource specialization. -/
theorem cell_hop (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceFullCorrect source hmac) (direction : Direction)
    (other : QueryImpl Other ProbComp) (work : OracleComp
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec + Other) Result)
    (stop : Direction → Nat) (hidden : 0 < stop direction) (ok : Result → Bool)
    (span : Direction → Result → Nat) (cands : Result → List RootOutput) (opposite qCand : Nat)
    (bounded : ∀ world result, result ∈ support (simulateQ (impl source world stop + other) work) →
      (cands result).length ≤ qCand) :
    (game source (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.cells
        (counts direction 0 opposite)) other work stop ok span cands).boolDistance
      (game source (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.cells
        (counts direction 1 opposite)) other work stop ok span cands) ≤
      coreLoss source hmac direction other work stop ok span cands opposite qCand := by
  have actual := (actual_cells source direction other work stop hidden ok span cands opposite).evalDist_eq
  have random := (random_cells source direction other work stop hidden ok span cands opposite).evalDist_eq
  simp only [ProbComp.boolDistance, actual, random]
  exact RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.core_bound source hmac correct
    (sampleContext opposite) parentAddress (observed source direction other work stop)
    (restOk source direction ok span cands) (hiddenCands direction span cands) qCand
    (observed_bounded source direction other work stop span cands qCand bounded)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.observed_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.observed_bounded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.coreLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.coreLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.cell_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHop.cell_hop
