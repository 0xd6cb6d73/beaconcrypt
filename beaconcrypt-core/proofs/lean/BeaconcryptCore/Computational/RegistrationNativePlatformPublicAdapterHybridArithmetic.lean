-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.BooleanDistance
import VCVio.OracleComp.EvalDist.Sum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! Generic hybrid and centered arithmetic for the initial-payload, archival later-disclosure and live forward-secrecy compositions. `Close x y loss` says that two extended nonnegative masses differ by at most `loss` in both directions. The lemmas chain adjacent hops, combine per-target sandwiches into one broad centered bound that charges an origin term once, give the weighted (APP) analogue against a fresh-byte baseline, convert two-sided bounds to the absolute centered advantage, and average a pointwise comparison over one shared startup sample. Everything here is probability arithmetic over abstract masses and games: no source execution, cryptographic comparison or secrecy premise is introduced, and every loss stays an explicit parameter. -/
open OracleComp OracleSpec ENNReal
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic

/-- Two extended nonnegative masses are within `loss` of each other in both directions. -/
def Close (x y loss : ℝ≥0∞) : Prop := x ≤ y + loss ∧ y ≤ x + loss

theorem Close.symm {x y loss : ℝ≥0∞} (close : Close x y loss) : Close y x loss :=
  ⟨close.2, close.1⟩

theorem Close.of_eq {x y : ℝ≥0∞} (loss : ℝ≥0∞) (same : x = y) : Close x y loss := by
  subst same
  exact ⟨le_self_add, le_self_add⟩

theorem Close.mono {x y loss bound : ℝ≥0∞} (close : Close x y loss) (le : loss ≤ bound) :
    Close x y bound :=
  ⟨close.1.trans (add_le_add le_rfl le), close.2.trans (add_le_add le_rfl le)⟩

theorem Close.trans {x y z first second : ℝ≥0∞} (left : Close x y first) (right : Close y z second) :
    Close x z (first + second) := by
  constructor
  · calc
      x ≤ y + first := left.1
      _ ≤ z + second + first := add_le_add right.1 le_rfl
      _ = z + (first + second) := by ring
  · calc
      z ≤ y + second := right.2
      _ ≤ x + first + second := add_le_add left.2 le_rfl
      _ = x + (first + second) := by ring

private theorem close_iff_absDiff (x y loss : ℝ≥0∞) : Close x y loss ↔ ENNReal.absDiff x y ≤ loss :=
  ENNReal.absDiff_le_iff.symm

theorem close_of_absDiff (x y loss : ℝ≥0∞) (bounded : ENNReal.absDiff x y ≤ loss) : Close x y loss :=
  (close_iff_absDiff x y loss).mpr bounded

theorem close_of_boolDistance (x y : ProbComp Bool) (loss : ℝ≥0∞)
    (bounded : ENNReal.ofReal (x.boolDistance y) ≤ loss) : Close (𝒟[x] {true}) (𝒟[y] {true}) loss := by
  constructor
  · exact (ProbComp.evalDist_apply_true_le_add_ofReal_boolDistance x y).trans (add_le_add le_rfl bounded)
  · have reverse := bounded
    rw [ProbComp.boolDistance_comm] at reverse
    exact (ProbComp.evalDist_apply_true_le_add_ofReal_boolDistance y x).trans (add_le_add le_rfl reverse)

private theorem evalDist_true_ne_top (x : ProbComp Bool) : 𝒟[x] {true} ≠ ⊤ := by
  rw [← prEvent_eq_evalDist_singleton _ true]
  exact prEvent_ne_top _

/-- The converse of `close_of_boolDistance`: two-sided closeness of the success masses bounds the Boolean distance. -/
theorem boolDistance_of_close (x y : ProbComp Bool) (loss : ℝ≥0∞) (close : Close (𝒟[x] {true}) (𝒟[y] {true}) loss) :
    ENNReal.ofReal (x.boolDistance y) ≤ loss := by
  by_cases infinite : loss = ⊤
  · rw [infinite]
    exact le_top
  · have first := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨evalDist_true_ne_top y, infinite⟩) close.1
    have second := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨evalDist_true_ne_top x, infinite⟩) close.2
    rw [ENNReal.toReal_add (evalDist_true_ne_top y) infinite] at first
    rw [ENNReal.toReal_add (evalDist_true_ne_top x) infinite] at second
    apply (ENNReal.ofReal_le_iff_le_toReal infinite).mpr
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Hop chains -/

/-- A chain of adjacent close masses indexed by `Fin (k+1)` is close end to end with the summed loss. -/
theorem close_of_chain {k : ℕ} (mass : Fin (k + 1) → ℝ≥0∞) (loss : Fin k → ℝ≥0∞)
    (hop : ∀ i, Close (mass i.castSucc) (mass i.succ) (loss i)) :
    Close (mass 0) (mass (Fin.last k)) (∑ i, loss i) := by
  induction k with
  | zero => simpa using Close.of_eq (x := mass 0) (y := mass 0) 0 rfl
  | succ k ih =>
      have front := ih (fun i => mass i.castSucc) (fun i => loss i.castSucc) (fun i => by
        simpa only [Fin.succ_castSucc] using hop i.castSucc)
      have last := hop (Fin.last k)
      rw [Fin.succ_last] at last
      rw [Fin.sum_univ_castSucc]
      exact front.trans last

/-- Adjacent Boolean-distance hops of games indexed by `Fin (k+1)` make the end games close with the summed loss. -/
theorem close_of_game_chain {k : ℕ} (games : Fin (k + 1) → ProbComp Bool) (loss : Fin k → ℝ≥0∞)
    (hop : ∀ i, ENNReal.ofReal ((games i.castSucc).boolDistance (games i.succ)) ≤ loss i) :
    Close (𝒟[games 0] {true}) (𝒟[games (Fin.last k)] {true}) (∑ i, loss i) :=
  close_of_chain (fun i => 𝒟[games i] {true}) loss fun i => close_of_boolDistance _ _ _ (hop i)

/-! ### Per-target sandwiches -/

/-- Winning closeness, eligibility closeness and ideal fairness give both centered sandwiches with weight one on the winning loss and one half on the eligibility loss. -/
theorem centered_of_close (realW realE idealW idealE winLoss eligibleLoss : ℝ≥0∞)
    (win : Close realW idealW winLoss) (eligible : Close realE idealE eligibleLoss)
    (fair : idealW = 2⁻¹ * idealE) :
    (realW ≤ 2⁻¹ * realE + winLoss + 2⁻¹ * eligibleLoss) ∧
      (2⁻¹ * realE ≤ realW + winLoss + 2⁻¹ * eligibleLoss) := by
  constructor
  · calc
      realW ≤ idealW + winLoss := win.1
      _ = 2⁻¹ * idealE + winLoss := by rw [fair]
      _ ≤ 2⁻¹ * (realE + eligibleLoss) + winLoss := add_le_add (mul_le_mul' le_rfl eligible.2) le_rfl
      _ = 2⁻¹ * realE + winLoss + 2⁻¹ * eligibleLoss := by ring
  · calc
      2⁻¹ * realE ≤ 2⁻¹ * (idealE + eligibleLoss) := mul_le_mul' le_rfl eligible.1
      _ = idealW + 2⁻¹ * eligibleLoss := by rw [fair, mul_add]
      _ ≤ realW + winLoss + 2⁻¹ * eligibleLoss := add_le_add win.2 le_rfl

/-- The weighted (APP) analogue of `centered_of_close` against a baseline coefficient `base`. -/
private theorem app_of_close (realW realE idealW idealE winLoss eligibleLoss base : ℝ≥0∞)
    (win : realW ≤ idealW + winLoss) (eligible : idealE ≤ realE + eligibleLoss)
    (fresh : idealW ≤ base * idealE) :
    realW ≤ base * realE + winLoss + base * eligibleLoss :=
  calc
    realW ≤ idealW + winLoss := win
    _ ≤ base * (realE + eligibleLoss) + winLoss :=
      add_le_add (fresh.trans (mul_le_mul' le_rfl eligible)) le_rfl
    _ = base * realE + winLoss + base * eligibleLoss := by ring

/-- A `Fin (k+1)` chain of games from a real game to a fair ideal game gives both centered sandwiches. -/
theorem target_of_chain {k : ℕ} (games : Fin (k + 1) → Bool → ProbComp Bool) (loss : Fin k → Bool → ℝ≥0∞)
    (hop : ∀ i w, ENNReal.ofReal ((games i.castSucc w).boolDistance (games i.succ w)) ≤ loss i w)
    (fair : 𝒟[games (Fin.last k) true] {true} = 2⁻¹ * 𝒟[games (Fin.last k) false] {true}) :
    (𝒟[games 0 true] {true} ≤ 2⁻¹ * 𝒟[games 0 false] {true} + (∑ i, loss i true) + 2⁻¹ * ∑ i, loss i false) ∧
      (2⁻¹ * 𝒟[games 0 false] {true} ≤ 𝒟[games 0 true] {true} + (∑ i, loss i true) + 2⁻¹ * ∑ i, loss i false) :=
  centered_of_close _ _ _ _ _ _ (close_of_game_chain (fun i => games i true) (fun i => loss i true) (fun i => hop i true))
    (close_of_game_chain (fun i => games i false) (fun i => loss i false) (fun i => hop i false)) fair

/-- The weighted (APP) chain analogue of `target_of_chain`. -/
theorem app_target_of_chain {k : ℕ} (games : Fin (k + 1) → Bool → ProbComp Bool) (loss : Fin k → Bool → ℝ≥0∞)
    (base : ℝ≥0∞)
    (hop : ∀ i w, ENNReal.ofReal ((games i.castSucc w).boolDistance (games i.succ w)) ≤ loss i w)
    (fresh : 𝒟[games (Fin.last k) true] {true} ≤ base * 𝒟[games (Fin.last k) false] {true}) :
    𝒟[games 0 true] {true} ≤ base * 𝒟[games 0 false] {true} + (∑ i, loss i true) + base * ∑ i, loss i false :=
  app_of_close _ _ _ _ _ _ _
    (close_of_game_chain (fun i => games i true) (fun i => loss i true) (fun i => hop i true)).1
    (close_of_game_chain (fun i => games i false) (fun i => loss i false) (fun i => hop i false)).2 fresh

private theorem three_hops (real mid world ideal : Bool → ProbComp Bool) (prefixLoss middleLoss recordLoss : Bool → ℝ≥0∞)
    (prefixHop : ∀ w, ENNReal.ofReal ((real w).boolDistance (mid w)) ≤ prefixLoss w)
    (middleHop : ∀ w, ENNReal.ofReal ((mid w).boolDistance (world w)) ≤ middleLoss w)
    (recordHop : ∀ w, ENNReal.ofReal ((world w).boolDistance (ideal w)) ≤ recordLoss w) :
    ∀ (i : Fin 3) w, ENNReal.ofReal ((![real, mid, world, ideal] i.castSucc w).boolDistance
      (![real, mid, world, ideal] i.succ w)) ≤ ![prefixLoss, middleLoss, recordLoss] i w := by
  intro i w
  match i with
  | 0 => exact prefixHop w
  | 1 => exact middleHop w
  | 2 => exact recordHop w

/-- Per-target LR sandwich from three distances and ideal fairness: the `k = 3` instance of `target_of_chain`. -/
theorem target_of_hops (real mid world ideal : Bool → ProbComp Bool) (prefixLoss middleLoss recordLoss : Bool → ℝ≥0∞)
    (prefixHop : ∀ w, ENNReal.ofReal ((real w).boolDistance (mid w)) ≤ prefixLoss w)
    (middleHop : ∀ w, ENNReal.ofReal ((mid w).boolDistance (world w)) ≤ middleLoss w)
    (recordHop : ∀ w, ENNReal.ofReal ((world w).boolDistance (ideal w)) ≤ recordLoss w)
    (fair : 𝒟[ideal true] {true} = 2⁻¹ * 𝒟[ideal false] {true}) :
    (𝒟[real true] {true} ≤ 2⁻¹ * 𝒟[real false] {true} + (prefixLoss true + middleLoss true + recordLoss true) +
        2⁻¹ * (prefixLoss false + middleLoss false + recordLoss false)) ∧
      (2⁻¹ * 𝒟[real false] {true} ≤ 𝒟[real true] {true} + (prefixLoss true + middleLoss true + recordLoss true) +
        2⁻¹ * (prefixLoss false + middleLoss false + recordLoss false)) := by
  have chain := target_of_chain (k := 3) ![real, mid, world, ideal] ![prefixLoss, middleLoss, recordLoss]
    (three_hops real mid world ideal prefixLoss middleLoss recordLoss prefixHop middleHop recordHop) fair
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at chain
  exact chain

/-- Per-target APP sandwich from three distances and a fresh-byte baseline: the `k = 3` instance of `app_target_of_chain`. -/
theorem app_target_of_hops (real mid world ideal : Bool → ProbComp Bool) (prefixLoss middleLoss recordLoss : Bool → ℝ≥0∞)
    (base : ℝ≥0∞)
    (prefixHop : ∀ w, ENNReal.ofReal ((real w).boolDistance (mid w)) ≤ prefixLoss w)
    (middleHop : ∀ w, ENNReal.ofReal ((mid w).boolDistance (world w)) ≤ middleLoss w)
    (recordHop : ∀ w, ENNReal.ofReal ((world w).boolDistance (ideal w)) ≤ recordLoss w)
    (fresh : 𝒟[ideal true] {true} ≤ base * 𝒟[ideal false] {true}) :
    𝒟[real true] {true} ≤ base * 𝒟[real false] {true} + (prefixLoss true + middleLoss true + recordLoss true) +
      base * (prefixLoss false + middleLoss false + recordLoss false) := by
  have chain := app_target_of_chain (k := 3) ![real, mid, world, ideal] ![prefixLoss, middleLoss, recordLoss] base
    (three_hops real mid world ideal prefixLoss middleLoss recordLoss prefixHop middleHop recordHop) fresh
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at chain
  exact chain

/-! ### Covers, origin charges and components -/

/-- Per-target centered sandwiches combine into one broad centered bound; the origin term (the part of the broad event no target covers) is charged once. -/
theorem centered_of_cover {T : Type} [Fintype T] (broad : Bool → ℝ≥0∞) (share : T → Bool → ℝ≥0∞) (origin : ℝ≥0∞)
    (loss : T → Bool → ℝ≥0∞) (cover : ∀ w, broad w ≤ origin + ∑ t, share t w)
    (mass : ∀ w, ∑ t, share t w ≤ broad w)
    (targets : ∀ t, (share t true ≤ 2⁻¹ * share t false + loss t true + 2⁻¹ * loss t false) ∧
      (2⁻¹ * share t false ≤ share t true + loss t true + 2⁻¹ * loss t false)) :
    (broad true ≤ 2⁻¹ * broad false + origin + (∑ t, loss t true) + 2⁻¹ * ∑ t, loss t false) ∧
      (2⁻¹ * broad false ≤ broad true + origin + (∑ t, loss t true) + 2⁻¹ * ∑ t, loss t false) := by
  have forward : ∑ t, share t true ≤ 2⁻¹ * ∑ t, share t false + (∑ t, loss t true) + 2⁻¹ * ∑ t, loss t false := by
    have summed := Finset.sum_le_sum (s := Finset.univ) fun t _ => (targets t).1
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using summed
  have reverse : 2⁻¹ * ∑ t, share t false ≤ ∑ t, share t true + (∑ t, loss t true) + 2⁻¹ * ∑ t, loss t false := by
    have summed := Finset.sum_le_sum (s := Finset.univ) fun t _ => (targets t).2
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using summed
  have halfOrigin : 2⁻¹ * origin ≤ origin := by
    calc
      2⁻¹ * origin ≤ 1 * origin := mul_le_mul' (by norm_num) le_rfl
      _ = origin := one_mul origin
  constructor
  · calc
      broad true ≤ origin + ∑ t, share t true := cover true
      _ ≤ origin + (2⁻¹ * broad false + (∑ t, loss t true) + 2⁻¹ * ∑ t, loss t false) :=
        add_le_add le_rfl (forward.trans (add_le_add (add_le_add (mul_le_mul' le_rfl (mass false)) le_rfl) le_rfl))
      _ = 2⁻¹ * broad false + origin + (∑ t, loss t true) + 2⁻¹ * ∑ t, loss t false := by ring
  · calc
      2⁻¹ * broad false ≤ 2⁻¹ * origin + 2⁻¹ * ∑ t, share t false := by
        rw [← mul_add]
        exact mul_le_mul' le_rfl (cover false)
      _ ≤ origin + (broad true + (∑ t, loss t true) + 2⁻¹ * ∑ t, loss t false) :=
        add_le_add halfOrigin (reverse.trans (add_le_add (add_le_add (mass true) le_rfl) le_rfl))
      _ = broad true + origin + (∑ t, loss t true) + 2⁻¹ * ∑ t, loss t false := by ring

/-- Exact target splits of the winning and eligibility masses with an uncovered remainder bounded by `origin`: a corollary of `centered_of_cover`. -/
theorem centered_of_split {T : Type} [Fintype T] (W E Wc Ec origin : ℝ≥0∞) (Wt Et : T → ℝ≥0∞)
    (loss : T → Bool → ℝ≥0∞) (splitW : W = ∑ t, Wt t + Wc) (splitE : E = ∑ t, Et t + Ec) (winE : Wc ≤ Ec)
    (changed : Ec ≤ origin)
    (targets : ∀ t, (Wt t ≤ 2⁻¹ * Et t + loss t true + 2⁻¹ * loss t false) ∧
      (2⁻¹ * Et t ≤ Wt t + loss t true + 2⁻¹ * loss t false)) :
    (W ≤ 2⁻¹ * E + origin + (∑ t, loss t true) + 2⁻¹ * ∑ t, loss t false) ∧
      (2⁻¹ * E ≤ W + origin + (∑ t, loss t true) + 2⁻¹ * ∑ t, loss t false) := by
  have result := centered_of_cover (fun w => if w then W else E) (fun t w => if w then Wt t else Et t) origin loss
    (fun w => by
      cases w
      · simp only [Bool.false_eq_true, ite_false, splitE]
        rw [add_comm]
        exact add_le_add changed le_rfl
      · simp only [ite_true, splitW]
        rw [add_comm]
        exact add_le_add (winE.trans changed) le_rfl)
    (fun w => by
      cases w
      · simp only [Bool.false_eq_true, ite_false, splitE]
        exact le_self_add
      · simp only [ite_true, splitW]
        exact le_self_add)
    (fun t => by simpa only [Bool.false_eq_true, ite_false, ite_true] using targets t)
  simpa only [Bool.false_eq_true, ite_false, ite_true] using result

/-- Exact component splits with no origin charge: a corollary of `centered_of_cover` with `origin = 0`. -/
theorem centered_of_components {T : Type} [Fintype T] (broad : Bool → ℝ≥0∞) (share : T → Bool → ℝ≥0∞)
    (loss : T → Bool → ℝ≥0∞) (split : ∀ w, broad w = ∑ t, share t w)
    (targets : ∀ t, (share t true ≤ 2⁻¹ * share t false + loss t true + 2⁻¹ * loss t false) ∧
      (2⁻¹ * share t false ≤ share t true + loss t true + 2⁻¹ * loss t false)) :
    (broad true ≤ 2⁻¹ * broad false + (∑ t, loss t true) + 2⁻¹ * ∑ t, loss t false) ∧
      (2⁻¹ * broad false ≤ broad true + (∑ t, loss t true) + 2⁻¹ * ∑ t, loss t false) := by
  have result := centered_of_cover broad share 0 loss (fun w => by rw [zero_add, split w])
    (fun w => (split w).ge) targets
  simpa only [add_zero] using result

/-- Weighted (APP) cover: one origin charge and one same-run baseline `base` on the total eligibility mass at most one. -/
theorem app_of_cover {T : Type} [Fintype T] (broad : ℝ≥0∞) (share : T → Bool → ℝ≥0∞) (origin base : ℝ≥0∞)
    (loss : T → Bool → ℝ≥0∞) (cover : broad ≤ origin + ∑ t, share t true) (mass : ∑ t, share t false ≤ 1)
    (targets : ∀ t, share t true ≤ base * share t false + loss t true + base * loss t false) :
    broad ≤ origin + base + (∑ t, loss t true) + base * ∑ t, loss t false := by
  have summed : ∑ t, share t true ≤ base * ∑ t, share t false + (∑ t, loss t true) + base * ∑ t, loss t false := by
    have each := Finset.sum_le_sum (s := Finset.univ) fun t _ => targets t
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using each
  have baseline : base * ∑ t, share t false ≤ base := by
    calc
      base * ∑ t, share t false ≤ base * 1 := mul_le_mul' le_rfl mass
      _ = base := mul_one base
  calc
    broad ≤ origin + ∑ t, share t true := cover
    _ ≤ origin + (base + (∑ t, loss t true) + base * ∑ t, loss t false) :=
      add_le_add le_rfl (summed.trans (add_le_add (add_le_add baseline le_rfl) le_rfl))
    _ = origin + base + (∑ t, loss t true) + base * ∑ t, loss t false := by ring

/-! ### Absolute centered advantage -/

/-- Two-sided centered bounds on finite masses give the absolute real centered advantage. -/
theorem absolute (win select loss : ℝ≥0∞) (finiteWin : win ≠ ⊤) (finiteSelect : select ≠ ⊤)
    (upper : win ≤ 2⁻¹ * select + loss) (lower : 2⁻¹ * select ≤ win + loss) :
    ENNReal.ofReal |win.toReal - (1 / 2 : ℝ) * select.toReal| ≤ loss := by
  by_cases infinite : loss = ⊤
  · rw [infinite]
    exact le_top
  · have finiteHalf : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by norm_num
    have first := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top finiteHalf finiteSelect, infinite⟩) upper
    have second := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finiteWin, infinite⟩) lower
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top finiteHalf finiteSelect) infinite, ENNReal.toReal_mul] at first
    rw [ENNReal.toReal_add finiteWin infinite, ENNReal.toReal_mul] at second
    have half : ((2 : ℝ≥0∞)⁻¹).toReal = (1 / 2 : ℝ) := by norm_num
    rw [half] at first second
    apply (ENNReal.ofReal_le_iff_le_toReal infinite).mpr
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `absolute` for the success masses of two Boolean games, whose finiteness is automatic. -/
theorem absolute_of_games (win select : ProbComp Bool) (loss : ℝ≥0∞)
    (upper : 𝒟[win] {true} ≤ 2⁻¹ * 𝒟[select] {true} + loss)
    (lower : 2⁻¹ * 𝒟[select] {true} ≤ 𝒟[win] {true} + loss) :
    ENNReal.ofReal |(𝒟[win] {true}).toReal - (1 / 2 : ℝ) * (𝒟[select] {true}).toReal| ≤ loss :=
  absolute _ _ _ (evalDist_true_ne_top win) (evalDist_true_ne_top select) upper lower

/-! ### Startup averaging -/

/-- A pointwise comparison on every supported startup sample averages over the same shared sample (public copy of the private `ArchivalIndexedGame.average`). -/
theorem average {A : Type} (prior : ProbComp A) (left right : A → ProbComp Bool) (error : A → ℝ≥0∞)
    (pointwise : ∀ context ∈ support prior, 𝒟[left context] {true} ≤ 𝒟[right context] {true} + error context) :
    𝒟[prior >>= left] {true} ≤ 𝒟[prior >>= right] {true} +
      ∑' context, Pr{let sampled ← prior}[sampled = context] * error context := by
  simp only [← prEvent_eq_evalDist_singleton _ true] at pointwise ⊢
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  calc
    _ ≤ ∑' context, Pr{let sampled ← prior}[sampled = context] *
        (Pr{let marked ← right context}[marked = true] + error context) :=
      ENNReal.tsum_le_tsum fun context => by
        by_cases supported : context ∈ support prior
        · exact mul_le_mul' le_rfl (pointwise context supported)
        · simp only [prEvent_eq_zero_of_not_mem_support _ supported, zero_mul, le_refl]
    _ = _ := by simp only [mul_add, ENNReal.tsum_add]

/-- Pointwise Boolean-distance bounds on every supported startup sample average to a distance bound on the shared-sample games. -/
theorem distance_of_average {A : Type} (prior : ProbComp A) (left right : A → ProbComp Bool) (error : A → ℝ≥0∞)
    (pointwise : ∀ context ∈ support prior,
      ENNReal.ofReal ((left context).boolDistance (right context)) ≤ error context) :
    ENNReal.ofReal ((prior >>= left).boolDistance (prior >>= right)) ≤
      ∑' context, Pr{let sampled ← prior}[sampled = context] * error context := by
  apply boolDistance_of_close
  constructor
  · exact average prior left right error fun context supported =>
      (close_of_boolDistance _ _ _ (pointwise context supported)).1
  · exact average prior right left error fun context supported =>
      (close_of_boolDistance _ _ _ (pointwise context supported)).2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.Close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.Close

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.Close.symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.Close.symm

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.Close.of_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.Close.of_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.Close.mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.Close.mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.Close.trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.Close.trans

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.close_of_absDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.close_of_absDiff

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.close_of_boolDistance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.close_of_boolDistance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.boolDistance_of_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.boolDistance_of_close

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.close_of_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.close_of_chain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.close_of_game_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.close_of_game_chain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.centered_of_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.centered_of_close

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.target_of_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.target_of_chain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.app_target_of_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.app_target_of_chain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.target_of_hops' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.target_of_hops

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.app_target_of_hops' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.app_target_of_hops

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.centered_of_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.centered_of_cover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.centered_of_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.centered_of_split

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.centered_of_components' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.centered_of_components

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.app_of_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.app_of_cover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.absolute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.absolute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.absolute_of_games' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.absolute_of_games

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.average' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.average

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.distance_of_average' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterHybridArithmetic.distance_of_average
