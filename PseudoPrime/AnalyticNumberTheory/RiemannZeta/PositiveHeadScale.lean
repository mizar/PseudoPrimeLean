/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevLogScaleConditions265
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Scales for the signed Chebyshev estimate -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For base x and scale D, use the positive half-width √x/D.
The intended range is log x ≥ 50 and 1 ≤ D ≤ log x. Both
one-sided averages in the Chebyshev estimate use this width. -/
noncomputable def phaseSpan (x D : ℝ) : ℝ :=
  Real.sqrt x / D

/-- For x > 0 and scale D, use height D²√x log x. In the range
log x ≥ 50 and 1 ≤ D ≤ log x this trades a larger upper cutoff
for a smaller smoothing remainder in the phase estimate. -/
noncomputable def phaseHeight (x D : ℝ) : ℝ :=
  D ^ 2 * Real.sqrt x * Real.log x

/-- For x ≥ exp(50) we have 50 ≤ log x. Apply monotonicity
of the logarithm for the common lower bound on the real base. -/
theorem phase_log_lower {x : ℝ} (hx : Real.exp 50 ≤ x) : 50 ≤ Real.log x := by
  have h := Real.log_le_log (Real.exp_pos _) hx
  rw [Real.log_exp] at h
  exact h

/-- On L ≥ 50 the upper tangent to log at 50 is at most L/12.
Bound the intercept using e^4 ≥ 50. The estimate controls the
three logarithmic factors allowed in the height. -/
private theorem phase_log_upper {L : ℝ} (hl : 50 ≤ L) : Real.log L ≤ L / 12 := by
  have h₀ : 0 < L := by linarith only [hl]
  have hb : Real.log 50 ≤ 4 := by
    apply (Real.log_le_iff_le_exp (by norm_num only)).mpr
    have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have hp := pow_le_pow_left₀ (by norm_num only) he 4
    rw [← Real.exp_natCast_mul] at hp
    norm_num only [Nat.cast_ofNat, mul_one] at hp
    exact le_trans (by norm_num only) hp
  have h := Real.log_le_sub_one_of_pos (div_pos h₀ (by norm_num only : (0 : ℝ) < 50))
  rw [Real.log_div h₀.ne' (by norm_num only)] at h
  linarith only [h, hb, hl]

/-- For x ≥ exp(50), 200(log x)² is at most √x. The established
cubic lower bound for the half-height exponential suffices. This
absorbs both the base normalization and the analytic remainders. -/
theorem phase_sqrt_lower {x : ℝ} (hx : Real.exp 50 ≤ x) : 200 * Real.log x ^ 2 ≤ Real.sqrt x := by
  have h := phase_log_lower hx
  have hp := exp_half_cubic265 (L := Real.log x) (by linarith only [h])
  rw [Real.exp_half, Real.exp_log ((Real.exp_pos _).trans_le hx)] at hp
  linarith only [hp, mul_le_mul_of_nonneg_right h (sq_nonneg (Real.log x))]

/-- In the same range √x ≥ 1000. Combine the lower bound
for the logarithm with the quadratic estimate for √x to justify
all numerical lower cutoffs in the tail estimates. -/
theorem phase_sqrt_large {x : ℝ} (hx : Real.exp 50 ≤ x) : 1000 ≤ Real.sqrt x := by
  have h := pow_le_pow_left₀ (by norm_num only) (phase_log_lower hx) 2
  linarith only [h, phase_sqrt_lower hx]

/-- For x ≥ exp(50) and D ≥ 1 the height is at least 1000.
Both D² and log x are at least one, so the square-root lower
bound puts the height in the range of the full ordinate tail. -/
theorem phaseHeight_large {x D : ℝ} (hx : Real.exp 50 ≤ x) (hd : 1 ≤ D) :
    1000 ≤ phaseHeight x D := by
  have h₁ := phase_sqrt_large hx
  have h₂ : 1 ≤ D ^ 2 := one_le_pow₀ hd
  have h₃ : 1 ≤ Real.log x := by linarith only [phase_log_lower hx]
  have hp := mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg x)
  rw [one_mul] at hp
  exact
    (h₁.trans hp).trans (le_mul_of_one_le_right (mul_nonneg (sq_nonneg D) (Real.sqrt_nonneg x)) h₃)

/-- If x ≥ exp(50) and 1 ≤ D ≤ log x then log(D²√x log x)
is at most 3(log x)/4. Expand the product and use the upper
tangent for log log x in the inverse-square tail bound. -/
theorem log_phaseHeight_le {x D : ℝ} (hx : Real.exp 50 ≤ x) (hd : 1 ≤ D) (hu : D ≤ Real.log x) :
    Real.log (phaseHeight x D) ≤ 3 / 4 * Real.log x := by
  have h₁ := zero_lt_one.trans_le hd
  have h₂ := (Real.exp_pos _).trans_le hx
  have h₃ := Real.sqrt_pos.mpr h₂
  rw [phaseHeight, Real.log_mul (mul_pos (pow_pos h₁ 2) h₃).ne' (h₁.trans_le hu).ne',
    Real.log_mul (pow_pos h₁ 2).ne' h₃.ne', Real.log_pow, Nat.cast_ofNat, Real.log_sqrt h₂.le]
  linarith only [Real.log_le_log h₁ hu, phase_log_upper (phase_log_lower hx)]

/-- If x ≥ exp(50) and 1 ≤ D ≤ log x, then 1 ≤ √x/D.
This justifies positivity of the width and bounds its reciprocal
in the Chebyshev remainder. -/
theorem phaseSpan_one {x D : ℝ} (hx : Real.exp 50 ≤ x) (hd : 1 ≤ D) (hu : D ≤ Real.log x) :
    1 ≤ phaseSpan x D := by
  rw [phaseSpan, le_div_iff₀ (zero_lt_one.trans_le hd), one_mul]
  have h := phase_log_lower hx
  linarith only [hu, phase_sqrt_lower hx,
    mul_le_mul_of_nonneg_right h (show 0 ≤ Real.log x by linarith only [h]), h]

/-- For x ≥ exp(50) and D ≥ 1 the lower endpoint x−√x/D
exceeds 1. Bound the span by √x and compare √x with its square
to meet the lower endpoint condition on both one-sided integrals. -/
theorem phaseSpan_left {x D : ℝ} (hx : Real.exp 50 ≤ x) (hd : 1 ≤ D) : 1 < x - phaseSpan x D := by
  have hh : phaseSpan x D ≤ Real.sqrt x := div_le_self (Real.sqrt_nonneg x) hd
  have h := phase_sqrt_large hx
  nlinarith only [hh, h, mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg x),
    Real.sq_sqrt ((Real.exp_pos _).trans_le hx).le]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
