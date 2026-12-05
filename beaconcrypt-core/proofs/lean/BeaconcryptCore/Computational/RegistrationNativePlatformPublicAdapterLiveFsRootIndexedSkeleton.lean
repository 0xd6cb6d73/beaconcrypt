-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSkeleton
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! The same KEM session can have several admitted root coordinates. A private finite occurrence partition charges the session root hop once, then sums the per-root initialization, lineage and CTX games. The root partition precedes initialization, so no sum of distinct hybrid masses is represented as a single Boolean experiment. This is arithmetic for concrete later instantiation, not a source selection or secrecy theorem. -/
open OracleComp OracleSpec
open scoped ENNReal
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexedSkeleton
open RegistrationNativePlatformPublicAdapterHybridArithmetic
open RegistrationNativePlatformPublicAdapterHybridArithmeticIndexed
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- Private root occurrence is a refinement after the original session root hop. -/
structure Telescope (Sess RootIndex : Type) [Fintype Sess] [Fintype RootIndex] (D : Nat)
    (share : Sess → Bool → ProbComp Bool) where
  root : Sess → Bool → ProbComp Bool
  rootPart : Sess → RootIndex → Bool → ProbComp Bool
  initialPart : Sess → RootIndex → Bool → ProbComp Bool
  atDepth : Sess → RootIndex → Direction → Nat → Nat → Bool → ProbComp Bool
  above : Sess → RootIndex → Direction → Nat → Nat → Bool → ProbComp Bool
  ideal : Sess → RootIndex → Direction → Nat → Bool → ProbComp Bool
  rootLoss : Sess → Bool → ENNReal
  initialLoss : Sess → RootIndex → Bool → ENNReal
  lineLoss : Sess → RootIndex → Direction → Nat → Bool → ENNReal
  ctxLoss : Sess → RootIndex → Direction → Nat → Bool → ENNReal
  rootHop : ∀ session winning, ENNReal.ofReal ((share session winning).boolDistance (root session winning)) ≤ rootLoss session winning
  rootSplit : ∀ session winning, 𝒟[root session winning] {true} =
    ∑ index, 𝒟[rootPart session index winning] {true}
  initialHop : ∀ session index winning,
    ENNReal.ofReal ((rootPart session index winning).boolDistance (initialPart session index winning)) ≤ initialLoss session index winning
  recordSplit : ∀ session index winning, 𝒟[initialPart session index winning] {true} =
    ∑ direction, ∑ depth ∈ Finset.range D, 𝒟[atDepth session index direction 0 depth winning] {true}
  aboveSplit : ∀ session index direction stage lower winning, lower ≤ D →
    𝒟[above session index direction stage lower winning] {true} =
      ∑ depth ∈ Finset.Ico lower D, 𝒟[atDepth session index direction stage depth winning] {true}
  lineHop : ∀ session index direction stage winning, stage + 1 < D →
    ENNReal.ofReal ((above session index direction stage (stage + 1) winning).boolDistance
      (above session index direction (stage + 1) (stage + 1) winning)) ≤ lineLoss session index direction stage winning
  ctxHop : ∀ session index direction depth winning, depth < D →
    ENNReal.ofReal ((atDepth session index direction depth depth winning).boolDistance
      (ideal session index direction depth winning)) ≤ ctxLoss session index direction depth winning
  fair : ∀ session index direction depth, depth < D →
    𝒟[ideal session index direction depth true] {true} = 2⁻¹ * 𝒟[ideal session index direction depth false] {true}

variable {Sess RootIndex : Type} [Fintype Sess] [Fintype RootIndex] {D : Nat}
variable {share : Sess → Bool → ProbComp Bool}

/-- The session root cost occurs once; actual initialization, lineage and CTX reductions are summed over the private finite root partition. -/
noncomputable def Telescope.sessionLoss (steps : Telescope Sess RootIndex D share) (session : Sess) (winning : Bool) : ENNReal :=
  steps.rootLoss session winning + (∑ index, steps.initialLoss session index winning) +
    (∑ index, ∑ direction, ∑ stage ∈ Finset.range (D - 1), steps.lineLoss session index direction stage winning) +
    ∑ index, ∑ direction, ∑ depth ∈ Finset.range D, steps.ctxLoss session index direction depth winning

noncomputable def Telescope.total (steps : Telescope Sess RootIndex D share) (winning : Bool) : ENNReal :=
  ∑ session, steps.sessionLoss session winning

/-- The original session mass is close to the summed ideal masses, with no duplication of the root cost. -/
theorem session_close (steps : Telescope Sess RootIndex D share) (session : Sess) (winning : Bool) :
    Close (𝒟[share session winning] {true})
      (∑ index, ∑ direction, ∑ depth ∈ Finset.range D, 𝒟[steps.ideal session index direction depth winning] {true})
      (steps.sessionLoss session winning) := by
  have localClose : ∀ index direction,
      Close (∑ depth ∈ Finset.range D, 𝒟[steps.atDepth session index direction 0 depth winning] {true})
        (∑ depth ∈ Finset.range D, 𝒟[steps.ideal session index direction depth winning] {true})
        ((∑ stage ∈ Finset.range (D - 1), steps.lineLoss session index direction stage winning) +
          ∑ depth ∈ Finset.range D, steps.ctxLoss session index direction depth winning) := by
    intro index direction
    have swaps := lineage_swap (fun stage depth => steps.atDepth session index direction stage depth winning)
      (fun stage lower => steps.above session index direction stage lower winning) D
      (fun stage => steps.lineLoss session index direction stage winning)
      (fun stage lower within => steps.aboveSplit session index direction stage lower winning within)
      (fun stage within => steps.lineHop session index direction stage winning within)
    have ctx := close_sum (Finset.range D)
      (fun depth => 𝒟[steps.atDepth session index direction depth depth winning] {true})
      (fun depth => 𝒟[steps.ideal session index direction depth winning] {true})
      (fun depth => steps.ctxLoss session index direction depth winning)
      (fun depth present => close_of_boolDistance _ _ _
        (steps.ctxHop session index direction depth winning (Finset.mem_range.mp present)))
    exact Close.trans ⟨swaps.1, swaps.2⟩ ctx
  have directionClose : ∀ index,
      Close (∑ direction, ∑ depth ∈ Finset.range D, 𝒟[steps.atDepth session index direction 0 depth winning] {true})
        (∑ direction, ∑ depth ∈ Finset.range D, 𝒟[steps.ideal session index direction depth winning] {true})
        ((∑ direction, ∑ stage ∈ Finset.range (D - 1), steps.lineLoss session index direction stage winning) +
          ∑ direction, ∑ depth ∈ Finset.range D, steps.ctxLoss session index direction depth winning) := by
    intro index
    have summed := close_sum Finset.univ _ _ _ (fun direction _ => localClose index direction)
    simpa only [Finset.sum_add_distrib] using summed
  have indexClose : ∀ index,
      Close (𝒟[steps.rootPart session index winning] {true})
        (∑ direction, ∑ depth ∈ Finset.range D, 𝒟[steps.ideal session index direction depth winning] {true})
        (steps.initialLoss session index winning +
          ((∑ direction, ∑ stage ∈ Finset.range (D - 1), steps.lineLoss session index direction stage winning) +
            ∑ direction, ∑ depth ∈ Finset.range D, steps.ctxLoss session index direction depth winning)) := by
    intro index
    have afterInitial := directionClose index
    rw [← steps.recordSplit session index winning] at afterInitial
    exact Close.trans (close_of_boolDistance _ _ _ (steps.initialHop session index winning)) afterInitial
  have summed := close_sum Finset.univ _ _ _ (fun index _ => indexClose index)
  simp only [Finset.sum_add_distrib] at summed
  rw [← steps.rootSplit session winning] at summed
  have rootClose := close_of_boolDistance _ _ _ (steps.rootHop session winning)
  simpa only [Telescope.sessionLoss, add_assoc] using Close.trans rootClose summed

/-- Every private-root ideal contributes the same original one-half winning relation. -/
theorem session_fair (steps : Telescope Sess RootIndex D share) (session : Sess) :
    (∑ index, ∑ direction, ∑ depth ∈ Finset.range D, 𝒟[steps.ideal session index direction depth true] {true}) =
      2⁻¹ * ∑ index, ∑ direction, ∑ depth ∈ Finset.range D, 𝒟[steps.ideal session index direction depth false] {true} := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro index _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro direction _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun depth present => steps.fair session index direction depth (Finset.mem_range.mp present)

/-- The original centered LOR bound follows from concrete indexed-root hops and the original session partition. -/
theorem lor_of_telescope {game : Bool → ProbComp Bool} (steps : Telescope Sess RootIndex D share)
    (split : ∀ winning, 𝒟[game winning] {true} = ∑ session, 𝒟[share session winning] {true}) :
    (𝒟[game true] {true} ≤ 2⁻¹ * 𝒟[game false] {true} + steps.total true + 2⁻¹ * steps.total false) ∧
    (2⁻¹ * 𝒟[game false] {true} ≤ 𝒟[game true] {true} + steps.total true + 2⁻¹ * steps.total false) :=
  centered_of_components (fun winning => 𝒟[game winning] {true})
    (fun session winning => 𝒟[share session winning] {true}) steps.sessionLoss split
    (fun session => centered_of_close _ _ _ _ _ _
      (session_close steps session true) (session_close steps session false) (session_fair steps session))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexedSkeleton

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexedSkeleton.Telescope.sessionLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexedSkeleton.Telescope.sessionLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexedSkeleton.Telescope.total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexedSkeleton.Telescope.total

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexedSkeleton.session_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexedSkeleton.session_close

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexedSkeleton.session_fair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexedSkeleton.session_fair

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexedSkeleton.lor_of_telescope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexedSkeleton.lor_of_telescope

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexedSkeleton.session_close includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmeticIndexed.lineage_swap, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmeticIndexed.close_sum]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexedSkeleton.lor_of_telescope includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexedSkeleton.session_close, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexedSkeleton.session_fair, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.centered_of_components]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexedSkeleton.Telescope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexedSkeleton.Telescope
