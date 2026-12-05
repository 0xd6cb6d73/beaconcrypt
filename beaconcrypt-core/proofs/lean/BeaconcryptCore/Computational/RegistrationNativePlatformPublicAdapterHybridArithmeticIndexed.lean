-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic
/-! Indexed hybrid arithmetic. `close_add`, `close_sum` and `close_of_range_chain` add closeness bounds over finite index sets and along `ℕ`-indexed hop chains. `bit_slot_target_bound` is the initial-payload per-target telescope: for each challenge bit the real winning and eligibility masses are close to a tracked game split over an optional slot index, every slot component is close to an ideal component, and the ideal components (and the no-slot component) are fair (the seal-loss argument is named `sealLoss` and the depth-event argument of `lineage_swap` is named `atDepth`, since `seal` and `at` are Lean keywords); the averaged real masses then satisfy both centered sandwiches with the material and seal losses charged with weight one for winning and one half for eligibility. `lineage_swap` reorders a lineage hybrid: summing, over every depth, the hop from lineage world `0` to lineage world `p` would charge `p` hops per depth, but routing through the depth-at-least events charges each adjacent world hop once, so the total charge is linear in the depth bound. Both are probability arithmetic over abstract masses and games and add no source, cryptographic or secrecy premise. -/
open OracleComp OracleSpec ENNReal
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmeticIndexed
open RegistrationNativePlatformPublicAdapterHybridArithmetic

/-! ### Indexed sums of close masses -/

theorem close_add {x y x' y' first second : ℝ≥0∞} (left : Close x y first) (right : Close x' y' second) :
    Close (x + x') (y + y') (first + second) := by
  constructor
  · calc
      x + x' ≤ (y + first) + (y' + second) := add_le_add left.1 right.1
      _ = y + y' + (first + second) := by ring
  · calc
      y + y' ≤ (x + first) + (x' + second) := add_le_add left.2 right.2
      _ = x + x' + (first + second) := by ring

theorem close_sum {ι : Type} (s : Finset ι) (f g loss : ι → ℝ≥0∞)
    (close : ∀ i ∈ s, Close (f i) (g i) (loss i)) :
    Close (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, loss i) := by
  constructor
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i member => (close i member).1
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i member => (close i member).2

/-- A chain of adjacent close masses indexed by `ℕ` is close end to end with the summed loss. -/
theorem close_of_range_chain (mass : ℕ → ℝ≥0∞) (n : ℕ) (loss : ℕ → ℝ≥0∞)
    (hop : ∀ i < n, Close (mass i) (mass (i + 1)) (loss i)) :
    Close (mass 0) (mass n) (∑ i ∈ Finset.range n, loss i) := by
  induction n with
  | zero => exact Close.of_eq _ rfl
  | succ n ih =>
      rw [Finset.sum_range_succ]
      exact (ih fun i lt => hop i (Nat.lt_succ_of_lt lt)).trans (hop n (Nat.lt_succ_self n))

/-- Real masses close to intermediate masses that already satisfy both centered sandwiches satisfy both centered sandwiches with the added losses. -/
theorem centered_transfer (realW realE midW midE realLossW realLossE midLossW midLossE : ℝ≥0∞)
    (win : Close realW midW realLossW) (eligible : Close realE midE realLossE)
    (upper : midW ≤ 2⁻¹ * midE + midLossW + 2⁻¹ * midLossE)
    (lower : 2⁻¹ * midE ≤ midW + midLossW + 2⁻¹ * midLossE) :
    (realW ≤ 2⁻¹ * realE + (realLossW + midLossW) + 2⁻¹ * (realLossE + midLossE)) ∧
      (2⁻¹ * realE ≤ realW + (realLossW + midLossW) + 2⁻¹ * (realLossE + midLossE)) := by
  constructor
  · calc
      realW ≤ midW + realLossW := win.1
      _ ≤ (2⁻¹ * midE + midLossW + 2⁻¹ * midLossE) + realLossW := add_le_add upper le_rfl
      _ ≤ (2⁻¹ * (realE + realLossE) + midLossW + 2⁻¹ * midLossE) + realLossW :=
        add_le_add (add_le_add (add_le_add (mul_le_mul' le_rfl eligible.2) le_rfl) le_rfl) le_rfl
      _ = 2⁻¹ * realE + (realLossW + midLossW) + 2⁻¹ * (realLossE + midLossE) := by ring
  · calc
      2⁻¹ * realE ≤ 2⁻¹ * (midE + realLossE) := mul_le_mul' le_rfl eligible.1
      _ = 2⁻¹ * midE + 2⁻¹ * realLossE := mul_add _ _ _
      _ ≤ (midW + midLossW + 2⁻¹ * midLossE) + 2⁻¹ * realLossE := add_le_add lower le_rfl
      _ ≤ ((realW + realLossW) + midLossW + 2⁻¹ * midLossE) + 2⁻¹ * realLossE :=
        add_le_add (add_le_add (add_le_add win.2 le_rfl) le_rfl) le_rfl
      _ = realW + (realLossW + midLossW) + 2⁻¹ * (realLossE + midLossE) := by ring

private theorem option_components {Slot : Type} [Fintype Slot] (hidW hidE : Bool → Option Slot → ℝ≥0∞)
    (idW idE : Bool → Slot → ℝ≥0∞) (sealLoss : Bool → Slot → Bool → ℝ≥0∞)
    (slotW : ∀ b s, Close (hidW b (some s)) (idW b s) (sealLoss b s true))
    (slotE : ∀ b s, Close (hidE b (some s)) (idE b s) (sealLoss b s false))
    (fairSome : ∀ s, ∑ b, idW b s = 2⁻¹ * ∑ b, idE b s) (fairNone : ∑ b, hidW b none = 2⁻¹ * ∑ b, hidE b none) :
    (∑ o, ∑ b, hidW b o ≤ 2⁻¹ * ∑ o, ∑ b, hidE b o + (∑ s, ∑ b, sealLoss b s true) + 2⁻¹ * ∑ s, ∑ b, sealLoss b s false) ∧
      (2⁻¹ * ∑ o, ∑ b, hidE b o ≤ ∑ o, ∑ b, hidW b o + (∑ s, ∑ b, sealLoss b s true) +
        2⁻¹ * ∑ s, ∑ b, sealLoss b s false) := by
  have slots (s : Slot) := centered_of_close (∑ b, hidW b (some s)) (∑ b, hidE b (some s)) (∑ b, idW b s)
    (∑ b, idE b s) (∑ b, sealLoss b s true) (∑ b, sealLoss b s false)
    (close_sum Finset.univ _ _ _ fun b _ => slotW b s) (close_sum Finset.univ _ _ _ fun b _ => slotE b s) (fairSome s)
  have forward := Finset.sum_le_sum (s := Finset.univ) fun s _ => (slots s).1
  have reverse := Finset.sum_le_sum (s := Finset.univ) fun s _ => (slots s).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at forward reverse
  rw [Fintype.sum_option, Fintype.sum_option]
  constructor
  · calc
      ∑ b, hidW b none + ∑ s, ∑ b, hidW b (some s) ≤
          2⁻¹ * ∑ b, hidE b none + (2⁻¹ * ∑ s, ∑ b, hidE b (some s) + (∑ s, ∑ b, sealLoss b s true) +
            2⁻¹ * ∑ s, ∑ b, sealLoss b s false) := add_le_add fairNone.le forward
      _ = 2⁻¹ * (∑ b, hidE b none + ∑ s, ∑ b, hidE b (some s)) + (∑ s, ∑ b, sealLoss b s true) +
          2⁻¹ * ∑ s, ∑ b, sealLoss b s false := by ring
  · calc
      2⁻¹ * (∑ b, hidE b none + ∑ s, ∑ b, hidE b (some s)) =
          2⁻¹ * ∑ b, hidE b none + 2⁻¹ * ∑ s, ∑ b, hidE b (some s) := mul_add _ _ _
      _ ≤ ∑ b, hidW b none + (∑ s, ∑ b, hidW b (some s) + (∑ s, ∑ b, sealLoss b s true) +
            2⁻¹ * ∑ s, ∑ b, sealLoss b s false) := add_le_add fairNone.ge reverse
      _ = ∑ b, hidW b none + ∑ s, ∑ b, hidW b (some s) + (∑ s, ∑ b, sealLoss b s true) +
          2⁻¹ * ∑ s, ∑ b, sealLoss b s false := by ring

/-- The initial-payload per-target telescope over challenge bits and optional slots (lane I plan section 2.1 `target_bound`). -/
theorem bit_slot_target_bound {Slot : Type} [Fintype Slot] (realW realE : Bool → ℝ≥0∞)
    (hidW hidE : Bool → Option Slot → ℝ≥0∞) (idW idE : Bool → Slot → ℝ≥0∞)
    (mat : Bool → Bool → ℝ≥0∞) (sealLoss : Bool → Slot → Bool → ℝ≥0∞)
    (matW : ∀ b, Close (realW b) (∑ o, hidW b o) (mat b true))
    (matE : ∀ b, Close (realE b) (∑ o, hidE b o) (mat b false))
    (slotW : ∀ b s, Close (hidW b (some s)) (idW b s) (sealLoss b s true))
    (slotE : ∀ b s, Close (hidE b (some s)) (idE b s) (sealLoss b s false))
    (fairSome : ∀ s, ∑ b, idW b s = 2⁻¹ * ∑ b, idE b s) (fairNone : ∑ b, hidW b none = 2⁻¹ * ∑ b, hidE b none) :
    let ℓ := fun w => 2⁻¹ * ∑ b, (mat b w + ∑ s, sealLoss b s w)
    2⁻¹ * ∑ b, realW b ≤ 2⁻¹ * (2⁻¹ * ∑ b, realE b) + ℓ true + 2⁻¹ * ℓ false ∧
      2⁻¹ * (2⁻¹ * ∑ b, realE b) ≤ 2⁻¹ * ∑ b, realW b + ℓ true + 2⁻¹ * ℓ false := by
  intro ℓ
  have components := option_components hidW hidE idW idE sealLoss slotW slotE fairSome fairNone
  have realWin : Close (∑ b, realW b) (∑ o, ∑ b, hidW b o) (∑ b, mat b true) := by
    rw [Finset.sum_comm]
    exact close_sum Finset.univ _ _ _ fun b _ => matW b
  have realEligible : Close (∑ b, realE b) (∑ o, ∑ b, hidE b o) (∑ b, mat b false) := by
    rw [Finset.sum_comm]
    exact close_sum Finset.univ _ _ _ fun b _ => matE b
  have total := centered_transfer _ _ _ _ _ _ _ _ realWin realEligible components.1 components.2
  have loss (w : Bool) : ℓ w = 2⁻¹ * (∑ b, mat b w + ∑ s, ∑ b, sealLoss b s w) := by
    show 2⁻¹ * ∑ b, (mat b w + ∑ s, sealLoss b s w) = _
    rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun b s => sealLoss b s w)]
  rw [loss true, loss false]
  constructor
  · calc
      2⁻¹ * ∑ b, realW b ≤ 2⁻¹ * (2⁻¹ * ∑ b, realE b + (∑ b, mat b true + ∑ s, ∑ b, sealLoss b s true) +
          2⁻¹ * (∑ b, mat b false + ∑ s, ∑ b, sealLoss b s false)) := mul_le_mul' le_rfl total.1
      _ = _ := by ring
  · calc
      2⁻¹ * (2⁻¹ * ∑ b, realE b) ≤ 2⁻¹ * (∑ b, realW b + (∑ b, mat b true + ∑ s, ∑ b, sealLoss b s true) +
          2⁻¹ * (∑ b, mat b false + ∑ s, ∑ b, sealLoss b s false)) := mul_le_mul' le_rfl total.2
      _ = _ := by ring

/-- Sanity instance of `bit_slot_target_bound`: with exact (zero-loss) hops and fair components the averaged real winning mass is exactly one half of the averaged real eligibility mass. -/
theorem bit_slot_target_exact {Slot : Type} [Fintype Slot] (realW realE : Bool → ℝ≥0∞)
    (hidW hidE : Bool → Option Slot → ℝ≥0∞) (idW idE : Bool → Slot → ℝ≥0∞)
    (matW : ∀ b, realW b = ∑ o, hidW b o) (matE : ∀ b, realE b = ∑ o, hidE b o)
    (slotW : ∀ b s, hidW b (some s) = idW b s) (slotE : ∀ b s, hidE b (some s) = idE b s)
    (fairSome : ∀ s, ∑ b, idW b s = 2⁻¹ * ∑ b, idE b s) (fairNone : ∑ b, hidW b none = 2⁻¹ * ∑ b, hidE b none) :
    2⁻¹ * ∑ b, realW b = 2⁻¹ * (2⁻¹ * ∑ b, realE b) := by
  have bound := bit_slot_target_bound realW realE hidW hidE idW idE (fun _ _ => 0) (fun _ _ _ => 0)
    (fun b => Close.of_eq 0 (matW b)) (fun b => Close.of_eq 0 (matE b))
    (fun b s => Close.of_eq 0 (slotW b s)) (fun b s => Close.of_eq 0 (slotE b s)) fairSome fairNone
  simp only [Finset.sum_const_zero, add_zero, mul_zero] at bound
  exact le_antisymm bound.1 bound.2

private theorem lineage_step (atDepth above : ℕ → ℕ → ProbComp Bool) (D : ℕ) (loss : ℕ → ℝ≥0∞)
    (split : ∀ k m, m ≤ D → 𝒟[above k m] {true} = ∑ p ∈ Finset.Ico m D, 𝒟[atDepth k p] {true})
    (hop : ∀ j, j + 1 < D → ENNReal.ofReal ((above j (j + 1)).boolDistance (above (j + 1) (j + 1))) ≤ loss j)
    (j : ℕ) (room : j + 1 < D) :
    Close (∑ p ∈ Finset.range j, 𝒟[atDepth p p] {true} + 𝒟[above j j] {true})
      (∑ p ∈ Finset.range (j + 1), 𝒟[atDepth p p] {true} + 𝒟[above (j + 1) (j + 1)] {true}) (loss j) := by
  have peel : 𝒟[above j j] {true} = 𝒟[atDepth j j] {true} + 𝒟[above j (j + 1)] {true} := by
    rw [split j j (by omega), split j (j + 1) (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  rw [peel, Finset.sum_range_succ, ← add_assoc]
  have step := close_add (Close.of_eq 0 (rfl : ∑ p ∈ Finset.range j, 𝒟[atDepth p p] {true} + 𝒟[atDepth j j] {true} =
    ∑ p ∈ Finset.range j, 𝒟[atDepth p p] {true} + 𝒟[atDepth j j] {true})) (close_of_boolDistance _ _ _ (hop j room))
  rwa [zero_add] at step

/-- Linear lineage hybrid: the depth-sum of the original-world events and the depth-sum of the diagonal events (world `p`, depth `p`) differ by at most one hop loss per adjacent world pair (Flive plan WP03). -/
theorem lineage_swap (atDepth above : ℕ → ℕ → ProbComp Bool) (D : ℕ) (loss : ℕ → ℝ≥0∞)
    (split : ∀ k m, m ≤ D → 𝒟[above k m] {true} = ∑ p ∈ Finset.Ico m D, 𝒟[atDepth k p] {true})
    (hop : ∀ j, j + 1 < D → ENNReal.ofReal ((above j (j + 1)).boolDistance (above (j + 1) (j + 1))) ≤ loss j) :
    (∑ p ∈ Finset.range D, 𝒟[atDepth 0 p] {true} ≤
        ∑ p ∈ Finset.range D, 𝒟[atDepth p p] {true} + ∑ j ∈ Finset.range (D - 1), loss j) ∧
      (∑ p ∈ Finset.range D, 𝒟[atDepth p p] {true} ≤
        ∑ p ∈ Finset.range D, 𝒟[atDepth 0 p] {true} + ∑ j ∈ Finset.range (D - 1), loss j) := by
  cases D with
  | zero => simp
  | succ n =>
      have chain := close_of_range_chain
        (fun k => ∑ p ∈ Finset.range k, 𝒟[atDepth p p] {true} + 𝒟[above k k] {true}) n loss
        (fun j lt => lineage_step atDepth above (n + 1) loss split hop j (by omega))
      have first : ∑ p ∈ Finset.range 0, 𝒟[atDepth p p] {true} + 𝒟[above 0 0] {true} =
          ∑ p ∈ Finset.range (n + 1), 𝒟[atDepth 0 p] {true} := by
        rw [Finset.sum_range_zero, zero_add, split 0 0 (by omega), Finset.range_eq_Ico]
      have last : ∑ p ∈ Finset.range n, 𝒟[atDepth p p] {true} + 𝒟[above n n] {true} =
          ∑ p ∈ Finset.range (n + 1), 𝒟[atDepth p p] {true} := by
        rw [split n n (by omega), Nat.Ico_succ_singleton, Finset.sum_singleton, Finset.sum_range_succ]
      rw [first, last] at chain
      rw [Nat.add_sub_cancel]
      exact chain

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmeticIndexed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmeticIndexed.close_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmeticIndexed.close_add

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmeticIndexed.close_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmeticIndexed.close_sum

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmeticIndexed.close_of_range_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmeticIndexed.close_of_range_chain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmeticIndexed.centered_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmeticIndexed.centered_transfer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmeticIndexed.bit_slot_target_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmeticIndexed.bit_slot_target_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmeticIndexed.bit_slot_target_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmeticIndexed.bit_slot_target_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmeticIndexed.lineage_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmeticIndexed.lineage_swap
