/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.NumberTheory.Chebyshev
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.LogGrid
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.PrimeTicks
import PseudoPrime.Analysis.LogTaylorBounds
import Mathlib.Tactic.Linarith

/-! # Lower bounds for the improved psi coefficient near the first prime powers -/

public section

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- The improved square-root envelope at a real input. The coefficient is the
Lee–Nosal coefficient minus 299/10000. It is used on each finite psi interval. -/
@[expose]
def psiMargin (x : ℝ) : Prop :=
  |Chebyshev.psi x - x| ≤
    Real.sqrt x * (Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi) - 299 / 10000)

/-- Read a lower logarithm in ten-thousandths from the certified grid ticks.
The scale is chosen for the tight cell immediately before 223. -/
theorem log_tick_four {n m : ℕ} (hn : 0 < n)
    (h : scale * m ≤ 10000 * (primeTicks gridTicks (gridTicks 32) n).1) :
    (m : ℝ) / 10000 ≤ Real.log n := by
  have hr : (scale : ℝ) * m ≤ 10000 * ((primeTicks gridTicks (gridTicks 32) n).1 : ℝ) := by
    exact_mod_cast h
  have hl := (primeTicks_sound hn.ne').1
  norm_num only [scale, Nat.cast_pow, Nat.cast_ofNat] at hr hl
  linarith only [hr, hl]

/-- The tangent at 27/5 bounds log L for positive L. Certify its intercept
by the rational Taylor interval and use log t ≤ t - 1. -/
private theorem log_tangent_low {L : ℝ} (hL : 0 < L) : Real.log L ≤ 5 / 27 * L + 6864 / 10000 := by
  have h :=
    (Analysis.rationalLogIntervalCheck_sound (N := 27 / 5) (j := 3) (n := 12) (lo := 1) (hi :=
        16864 / 10000) (by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  have ht := Real.log_le_sub_one_of_pos (div_pos hL (by norm_num only : (0 : ℝ) < 27 / 5))
  rw [Real.log_div hL.ne' (by norm_num only : (27 : ℝ) / 5 ≠ 0)] at ht
  linarith only [h, ht]

/-- Transfer a lower bound y for log x and a nonnegative coefficient c to the
improved envelope by the tangent estimate and the upper bound for pi. -/
theorem psi_margin_of_lower {x y c : ℝ} (hy : 4 ≤ y) (hl : y ≤ Real.log x) (hc : 0 ≤ c)
    (hp : |Chebyshev.psi x - x| ≤ c * Real.sqrt x)
    (hnum : 8 * (31416 / 10000) * (c + 299 / 10000) ≤ y * (22 / 27 * y - 6864 / 10000)) :
    psiMargin x := by
  have ht := log_tangent_low (show 0 < Real.log x by linarith only [hy, hl])
  have hg : 22 / 27 * y - 6864 / 10000 ≤ Real.log x - Real.log (Real.log x) := by
    linarith only [hl, ht]
  have hm := mul_le_mul hl hg (by linarith only [hy]) (by linarith only [hl, hy])
  have hπ :=
    mul_le_mul_of_nonneg_right (show Real.pi ≤ 31416 / 10000 by linarith only [Real.pi_lt_d4])
      (show 0 ≤ c + 299 / 10000 by linarith only [hc])
  apply hp.trans
  rw [mul_comm c]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg x)
  apply le_sub_iff_add_le.mpr
  apply (le_div_iff₀ (mul_pos (by norm_num only) Real.pi_pos)).mpr
  linarith only [hm, hπ, hnum]

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
