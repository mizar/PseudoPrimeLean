/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandLaplace
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGamma

/-! # Centered Laplace terms for the spectral correction -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Twice the Laplace integral of the difference from the origin.
At the gamma rates this is one summand of the spatial integral. -/
noncomputable def bandDelta (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * (f 0 / r - bandLaplace f r)

/-- Expand the constant part explicitly on the positive half-line. -/
theorem BandSource.delta_eq {f : ℝ → ℝ} {R r : ℝ} (h : BandSource f R) (hr : 0 < r) :
    bandDelta f r =
      2 * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-r * x) * (f 0 - f x) := by
  have he := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0
  have hi := (h.laplace_integrable r).integrableOn (s := Set.Ioi 0)
  simp only [mul_sub]
  rw [MeasureTheory.integral_sub (he.mul_const (f 0)) hi, MeasureTheory.integral_mul_const,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hr)]
  simp only [mul_zero, Real.exp_zero, bandDelta, bandLaplace]
  ring

/-- At every gamma rate the main row uses the existing signed
lag polynomial exactly, without resampling the staircase. -/
theorem ShortRow.Valid.delta_main {w : ShortRow} (hw : w.Valid)
    (hl : w.s * w.n = 1600) (j : ℕ) :
    bandDelta w.mainTest (gridGammaRate j) = gridGammaTerm (w.s * w.n) w.fine j := by
  obtain ⟨hf, h0, _⟩ := hw.band_main hl
  have hr : 0 < gridGammaRate j := add_pos_of_pos_of_nonneg (by norm_num only)
    (mul_nonneg (by norm_num only) (Nat.cast_nonneg _))
  rw [hf.1.delta_eq hr, h0, mainTest, grid_laplace hw.mass_pos hr, gridGammaTerm]
  ring

/-- The centered transform after a terminal solve uses only the
previous centered term and the two values at zero. -/
theorem BandSource.delta_solve {f : ℝ → ℝ} {R a r : ℝ} (h : BandSource f R)
    (ha : a ≠ 0) (hz : bandMoment f Real.cos a R 0 = 0) (hr : 0 < r) :
    bandDelta (bandSolve f a R) r =
      (bandDelta f r + 2 * (a ^ 2 * bandSolve f a R 0 - f 0) / r) / (r ^ 2 + a ^ 2) := by
  rw [eq_div_iff (add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (sq_nonneg a)).ne']
  unfold bandDelta
  apply mul_left_cancel₀ hr.ne'
  simp only [div_eq_mul_inv]
  linear_combination -2 * r * h.laplace_solve ha hz r +
    (2 * r ^ 2 * bandSolve f a R 0) * mul_inv_cancel₀ hr.ne'

/-- Linearity of the centered transform for compact sources gives
the signed combination used by both endpoint tests. -/
theorem BandSource.delta_linear {f g : ℝ → ℝ} {R : ℝ} (hf : BandSource f R)
    (hg : BandSource g R) (c d r : ℝ) :
    bandDelta (fun x ↦ c * f x + d * g x) r = c * bandDelta f r + d * bandDelta g r := by
  have hi := (hf.laplace_integrable r).integrableOn (s := Set.Ioi 0)
  have hj := (hg.laplace_integrable r).integrableOn (s := Set.Ioi 0)
  unfold bandDelta bandLaplace
  simp only [mul_add, mul_left_comm (Real.exp _) c, mul_left_comm (Real.exp _) d]
  rw [MeasureTheory.integral_add (hi.const_mul c) (hj.const_mul d),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
