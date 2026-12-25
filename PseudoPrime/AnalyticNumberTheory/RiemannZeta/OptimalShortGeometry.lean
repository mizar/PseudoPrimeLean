/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalBoxCheck
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCertifiedCenters
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondSpacing
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondMass
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSecondUpper

/-! # Common spacing and upper mass for prefixes of the center table -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The rational mass and gap test together with the certified prefix
supplies every geometric hypothesis for a uniform band. -/
theorem phase_boxes_of_prefix {n : ℕ} {M D : ℚ} (h : CertifiedCenters (n + 1))
    (hb : phaseBoxCheck (fun i : Fin (n + 1) ↦ optimalCenter i.val) M D = true) :
    PhaseBoxes (fun i : Fin (n + 1) ↦ (optimalCenter i.val : ℝ)) (M : ℝ) (D : ℝ) := by
  exact phase_boxes_of_check hb (fun i ↦ h i.val i.isLt)

/-- The rounded upper weight is nonnegative because the left endpoint is positive. -/
private theorem upper_weight_nonneg (i : ℕ) (hi : i < 5500) :
    0 ≤ phaseFloor (2 / (optimalCenter i - 1 / 1000000)) + 1 / 10 ^ 12 := by
  have hl : 14 ≤ optimalCenter i := lower_5500 ⟨i, hi⟩
  have hp : 0 ≤ optimalCenter i - 1 / 1000000 := by linarith only [hl]
  unfold phaseFloor
  refine
    add_nonneg (div_nonneg (Int.cast_nonneg (Int.floor_nonneg.mpr ?_)) (by norm_num only))
      (by norm_num only)
  exact mul_nonneg (div_nonneg (by norm_num only) hp) (by norm_num only)

/-- Every prefix inherits the upper mass bound by dropping nonnegative summands. -/
private theorem upper_prefix {n : ℕ} (hn : n ≤ 5500) :
    (∑ i : Fin n, (phaseFloor (2 / (optimalCenter i.val - 1 / 1000000)) + 1 / 10 ^ 12)) ≤
      7428 / 1000 := by
  apply le_trans _ upper_5500
  let w := fun i => phaseFloor (2 / (optimalCenter i - 1 / 1000000)) + 1 / 10 ^ 12
  rw [Fin.sum_univ_eq_sum_range w n, Fin.sum_univ_eq_sum_range w 5500]
  exact
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
      (fun i hi _ => upper_weight_nonneg i (Finset.mem_range.mp hi))

/-- The integer spacing check and upper mass bound apply to any prefix.
Only the lower mass and curvature sums need separate bounds for each size. -/
theorem short_prefix_check {n : ℕ} (hn : n ≤ 5499) {M D : ℚ}
    (hm : M ≤ ∑ i : Fin (n + 1), phaseFloor (2 / (optimalCenter i.val + 1 / 1000000)))
    (hd : (∑ i : Fin (n + 1), 2 * (optimalCenter i.val + 1 / 1000000)) ≤ D) :
    phaseBoxCheck (fun i : Fin (n + 1) ↦ optimalCenter i.val) M D = true := by
  have hu : n + 1 ≤ 5500 := Nat.succ_le_succ hn
  simp only [phaseBoxCheck, decide_eq_true_eq]
  exact
    ⟨fun i => lower_5500 ⟨i.val, i.isLt.trans_le hu⟩, fun i =>
      gaps_5500 ⟨i.val, i.isLt.trans_le hn⟩, hm, hd, upper_prefix hu⟩

/-- Given a certified prefix, combine its two numerical bounds with the common
spacing and upper weight bound. No later endpoint witnesses are needed. -/
theorem short_prefix_boxes {n : ℕ} (hn : n ≤ 5499) (hc : CertifiedCenters (n + 1)) {M D : ℚ}
    (hm : M ≤ ∑ i : Fin (n + 1), phaseFloor (2 / (optimalCenter i.val + 1 / 1000000)))
    (hd : (∑ i : Fin (n + 1), 2 * (optimalCenter i.val + 1 / 1000000)) ≤ D) :
    PhaseBoxes (fun i : Fin (n + 1) ↦ (optimalCenter i.val : ℝ)) (M : ℝ) (D : ℝ) := by
  exact phase_boxes_of_prefix hc (short_prefix_check hn hm hd)

/-- Combine the three independent rational checks with all certified centers. -/
theorem short_boxes_full (hc : CertifiedCenters 5500) :
    PhaseBoxes (fun i : Fin 5500 ↦ (optimalCenter i.val : ℝ)) 7.426 35279000 := by
  have ht := short_prefix_boxes (n := 5499) le_rfl hc mass_5500 curve_5500
  norm_num only [Rat.cast_ofNat] at ht ⊢
  exact ht

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
