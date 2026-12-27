/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100Isolation
public import PseudoPrime.Analysis.IntervalMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Lower bound for the weighted mass of shifted integrals -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The closed interval of radius 23/40 about y. Translating it by at most
1/2 keeps the center inside and each endpoint at most 43/40 from y.
These are the disjoint domains used in the weighted square integral. -/
noncomputable def lowShiftInterval (y : ℝ) : Set ℝ :=
  Set.Icc (y - 23 / 40) (y + 23 / 40)

/-- Every interval attached to an isolated low zero is contained in [12,100].
Use its two height bounds to restrict the continuity hypothesis. -/
theorem IsolatedLowZero.interval_subset {y : ℝ} (hy : IsolatedLowZero y) :
    lowShiftInterval y ⊆ Set.Icc 12 100 := by
  intro t ht
  exact ⟨by linarith only [hy.lower, ht.1], by linarith only [hy.upper, ht.2]⟩

/-- Two centers in increasing order with a gap above 6/5 have disjoint
closed intervals of radius 23/40. Compare endpoints for the integral sum. -/
private theorem low_shift_disjoint {x y : ℝ} (h : x + 6 / 5 < y) :
    Disjoint (lowShiftInterval x) (lowShiftInterval y) := by
  apply Set.disjoint_left.mpr
  intro t hx hy
  linarith only [hx.2, hy.1, h]

/-- If the amplitude bound M ≤ yx and Cauchy-Schwarz x² ≤ 1.15w hold,
the weighted square integral is at least 0.83 M²/y. The lower height
bound absorbs the offset of the left endpoint, even when c is zero. -/
private theorem low_shift_weight {y x w c M : ℝ} (hy : 1413 / 100 < y) (hc : 0 ≤ c) (hw : 0 ≤ w)
    (hM : 0 ≤ M) (hm : M ≤ y * x) (hx : x ^ 2 ≤ 23 / 20 * w) :
    83 / 100 * M ^ 2 * (1 / y) ≤ (c + (y - 23 / 40)) * w := by
  have hp : 0 < y := by linarith only [hy]
  have hd : 83 / 100 * (23 / 20) * y ≤ c + (y - 23 / 40) := by linarith only [hy, hc]
  rw [← div_eq_mul_one_div, div_le_iff₀ hp]
  nlinarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg y), pow_le_pow_left₀ hM hm 2,
    mul_le_mul_of_nonneg_right hd (mul_nonneg hw hp.le)]

/-- On a single interval about an isolated low zero, an integral of norm at least
M/y forces weighted mass at least 0.83 M²/y. Apply complex Cauchy-Schwarz
and bound the affine weight from below at the left endpoint. -/
private theorem local_shift_mass {y M c : ℝ} {V : ℝ → ℂ} (hy : IsolatedLowZero y) (hM : 0 ≤ M)
    (hc : 0 ≤ c) (hv : ContinuousOn V (lowShiftInterval y))
    (hm : M ≤ y * ‖∫ t in lowShiftInterval y, V t‖) :
    83 / 100 * M ^ 2 * (1 / y) ≤ ∫ t in lowShiftInterval y, (c + t) * ‖V t‖ ^ 2 := by
  have h := Analysis.norm_integral_Icc_sq_le (by linarith only : y - 23 / 40 ≤ y + 23 / 40) hv
  rw [show y + 23 / 40 - (y - 23 / 40) = 23 / 20 by ring] at h
  exact
    le_trans
      (low_shift_weight hy.lower hc (MeasureTheory.integral_nonneg fun t => sq_nonneg ‖V t‖) hM hm
        h)
      (Analysis.integral_sq_le_affine hv)

/-- Ordered zeros with gaps above 6/5 give pairwise disjoint integration
intervals. Sort each pair to apply the one-sided comparison. -/
private theorem low_shift_pairwise {g : Fin 29 → ℝ} (hg : ∀ i j, i < j → g i + 6 / 5 < g j) :
    Pairwise fun i j => Disjoint (lowShiftInterval (g i)) (lowShiftInterval (g j)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact low_shift_disjoint (hg i j h)
  · exact (low_shift_disjoint (hg j i h)).symm

/-- The 29 reciprocal weights sum to more than 74/125. Multiply by
the nonnegative local factor and round down to the public coefficient. -/
private theorem low_shift_total {g : Fin 29 → ℝ} (M : ℝ) (hs : 74 / 125 < ∑ i, 1 / g i) :
    49 / 100 * M ^ 2 ≤ ∑ i, 83 / 100 * M ^ 2 * (1 / g i) := by
  rw [← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_right hs.le (sq_nonneg M)
  linarith only [h, sq_nonneg M]

/-- Under RH let V be continuous on [12,100], let c and M be nonnegative,
and suppose that each isolated low zero at height y contributes a complex
integral of norm at least M/y on [y − 0.575,y + 0.575]. Then the integral
of (c+t) times the squared norm of V on [12,100] is at least 0.49 M².
Combine the local estimates on the 29 disjoint certified intervals.
This reduces the lower bound for a translated mean to one local integral. -/
theorem low_shift_mass (hRH : RiemannHypothesis) {V : ℝ → ℂ} {M c : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hv : ContinuousOn V (Set.Icc 12 100))
    (hm : ∀ y : ℝ, IsolatedLowZero y → M ≤ y * ‖∫ t in lowShiftInterval y, V t‖) :
    49 / 100 * M ^ 2 ≤ ∫ t in Set.Icc 12 100, (c + t) * ‖V t‖ ^ 2 := by
  obtain ⟨g, hz, hg, hs⟩ := exists_isolated_low_zeros hRH
  have hsub := fun i => (hz i).interval_subset
  have hi : ContinuousOn (fun t => (c + t) * ‖V t‖ ^ 2) (Set.Icc 12 100) :=
    (continuousOn_const.add continuousOn_id).mul (hv.norm.pow 2)
  refine
    (low_shift_total M hs).trans
      (le_trans ?_
        (Analysis.sum_local_integrals_le measurableSet_Icc hi.integrableOn_Icc ?_
          (fun _ => measurableSet_Icc) (low_shift_pairwise hg) hsub))
  · exact
      Finset.sum_le_sum fun i _ => local_shift_mass (hz i) hM hc (hv.mono (hsub i)) (hm _ (hz i))
  · exact fun t ht => mul_nonneg (add_nonneg hc (by linarith only [ht.1])) (sq_nonneg _)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
