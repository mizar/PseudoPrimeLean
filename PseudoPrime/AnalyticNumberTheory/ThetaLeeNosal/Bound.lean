/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Complex.ExponentialBounds
public import PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.Lower
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevPsiLeeNosal

/-! # The two-sided Lee–Nosal bound for theta -/

public section

namespace PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal

/-- For y at least 50, the integer lower bound for psi at the floor of y
gives a uniform lower bound of 13y/20, allowing for the loss of one unit. -/
private theorem psi_floor_lower {y : ℝ} (hy : 50 ≤ y) : 13 / 20 * y ≤ Chebyshev.psi y := by
  have hn : 7 ≤ ⌊y⌋₊ :=
    Nat.le_floor
      (by
        norm_num only [Nat.cast_ofNat]; linarith only [hy])
  have hf := Chebyshev.psi_ge_of_seven_le hn
  have hb :=
    mul_le_mul_of_nonneg_left (show 2 / 3 ≤ Real.log 2 by linarith only [Real.log_two_gt_d9])
      (Nat.cast_nonneg (α := ℝ) ⌊y⌋₊)
  apply le_trans _ (Chebyshev.psi_mono (Nat.floor_le ((by norm_num only : (0 : ℝ) ≤ 50).trans hy)))
  linarith only [hb, hf, Nat.lt_floor_add_one y, hy]

/-- For x at least 2657 the square powers alone contribute at least 13/20
of the square root to the difference between psi and theta. -/
private theorem square_contribution {x : ℝ} (hx : 2657 ≤ x) :
    13 / 20 * Real.sqrt x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  have h :=
    Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi ((by norm_num only : (0 : ℝ) ≤ 2657).trans hx)
  have hs :=
    psi_floor_lower (Real.le_sqrt_of_sq_le ((by norm_num only : (50 : ℝ) ^ 2 ≤ 2657).trans hx))
  rw [Real.sqrt_eq_rpow, one_div] at hs ⊢
  exact
    hs.trans
      ((le_add_of_nonneg_right (Chebyshev.psi_nonneg _)).trans
        ((le_add_of_nonneg_right (Chebyshev.psi_nonneg _)).trans h))

/-- Under RH the normalized upper theta error is at least 27/40 below
the Lee–Nosal envelope from 2657 onward. Subtract the square contribution
from the upper psi estimate with its 299/10000 margin. -/
theorem theta_upper_margin_of_RH (hRH : RiemannHypothesis) {x : ℝ} (hx : 2657 ≤ x) :
    (Chebyshev.theta x - x) / Real.sqrt x ≤
      Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) - 27 / 40 := by
  have hs := Real.sqrt_pos.mpr ((by norm_num only : (0 : ℝ) < 2657).trans_le hx)
  have hp := Arithmetic.psi_margin_of_RH hRH ((by norm_num only : (101 : ℝ) ≤ 2657).trans hx)
  apply (div_le_iff₀ hs).2
  linarith only [(abs_le.mp ((div_le_iff₀ hs).1 hp)).2, square_contribution hx, hs]

/-- Under RH the two-sided normalized theta error retains a margin of 35/1000
through 42488128. Combine the analytic upper estimate with the finite sieve. -/
theorem theta_margin_finite_of_RH (hRH : RiemannHypothesis) {x : ℝ} (hx : 2657 ≤ x)
    (hy : x ≤ 42488128) :
    |Chebyshev.theta x - x| / Real.sqrt x ≤
      Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) - 35 / 1000 := by
  rw [abs_eq_max_neg, neg_sub, ← max_div_div_right (Real.sqrt_nonneg x)]
  exact
    max_le (by linarith only [theta_upper_margin_of_RH hRH hx]) (theta_lower_margin_finite hx hy)

/-- Under RH both normalized absolute theta bounds hold from 2657.
For the upper half use the square contribution for the first bound and
theta ≤ psi for the second. Combine with the lower estimates. -/
theorem theta_sinc_of_RH (hRH : RiemannHypothesis) {x : ℝ} (hx : 2657 ≤ x) :
    |Chebyshev.theta x - x| / Real.sqrt x ≤
      min (RiemannZeta.leeNosalPsiLog (Real.log x) - 35 / 1000)
        (RiemannZeta.sincLogBound (37 / 4) (Real.log x)) := by
  rw [abs_eq_max_neg, neg_sub, ← max_div_div_right (Real.sqrt_nonneg x)]
  refine max_le (le_min ?_ ?_) (theta_lower_sinc_of_RH hRH hx)
  · exact (theta_upper_margin_of_RH hRH hx).trans (sub_le_sub_left (by norm_num only) _)
  have ht := (sub_le_sub_right (Chebyshev.theta_le_psi x) x).trans (le_abs_self _)
  have hp :=
    (RiemannZeta.psi_sinc_of_RH hRH (by linarith only [hx] : 101 ≤ x)).trans (min_le_right _ _)
  refine ((div_le_div_of_nonneg_right ht (Real.sqrt_nonneg x)).trans hp).trans ?_
  have hl := Real.log_pos (by linarith only [hx] : 1 < x)
  exact
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right (by norm_num only) _) hl.le)
      (mul_pos (by norm_num only) Real.pi_pos).le

/-- Given the simultaneous sinc bound at `x`, the normalized θ error satisfies the
Lee–Nosal bound at the same point. The first estimate saves `35 / 1000`.
Dropping this nonnegative saving requires no additional hypothesis. -/
theorem theta_lee_nosal_of_sinc {x : ℝ}
    (h :
      |Chebyshev.theta x - x| / Real.sqrt x ≤
        min (RiemannZeta.leeNosalPsiLog (Real.log x) - 35 / 1000)
          (RiemannZeta.sincLogBound (37 / 4) (Real.log x))) :
    |Chebyshev.theta x - x| / Real.sqrt x ≤ RiemannZeta.leeNosalPsiLog (Real.log x) := by
  exact (le_min_iff.mp h).1.trans (sub_le_self _ (by norm_num only))

/-- Under RH, the normalized absolute theta error satisfies the Lee–Nosal bound for
every real x ≥ 2657. Drop the margin in the simultaneous estimate. -/
theorem theta_lee_nosal_of_RH (hRH : RiemannHypothesis) {x : ℝ} (hx : 2657 ≤ x) :
    |Chebyshev.theta x - x| / Real.sqrt x ≤
      Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) := by
  exact theta_lee_nosal_of_sinc (theta_sinc_of_RH hRH hx)

end PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal
