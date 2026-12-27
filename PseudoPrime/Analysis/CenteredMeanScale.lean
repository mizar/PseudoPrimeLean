/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.CenteredMeanSquare
public import PseudoPrime.Analysis.LogMeanScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From the centered mass to a normalized real error -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- For a ≤ T = exp(L/2), assume that the radius r is positive, the offset
at the shifted left endpoint is at least one and c+r ≤ 2. For L ≥ 50,
the logarithm in weighted Cauchy-Schwarz is at most 0.50001 L.
Bound the quotient by the shifted numerator. -/
private theorem log_mass_ratio {a T L r c : ℝ} (hL : 50 ≤ L) (hT : T = Real.exp (L / 2))
    (hr : 0 < r) (ha : a ≤ T) (hp : 1 ≤ c + (a - r)) (hq : c + r ≤ 2) :
    Real.log ((c + (T + r)) / (c + (a - r))) ≤ 50001 / 100000 * L := by
  have hd : 0 < c + (a - r) := by linarith only [hp]
  have hn : 0 < c + (T + r) := by linarith only [hd, ha, hr]
  apply log_shift_ratio_le hL (div_pos hn hd)
  exact (div_le_self hn.le hp).trans (by linarith only [hT, hq])

/-- Let L ≥ 50, T = exp(L/2), r positive, a ≤ T, c+r ≤ 2 and c+a−r ≥ 1.
For a locally interval integrable complex f supported in [a,T], its
integral times sqrt(e)/π has norm at most 0.3711 L² times the square
root of the centered mass divided by L³ under the root. Use the common
logarithmic ratio estimate and normalize the weighted square bound. -/
theorem norm_le_centeredMass {a T L r c : ℝ} {f : ℝ → ℂ} (hL : 50 ≤ L) (hT : T = Real.exp (L / 2))
    (hr : 0 < r) (ha : a ≤ T) (hp : 1 ≤ c + (a - r)) (hq : c + r ≤ 2)
    (hf : ∀ p q, IntervalIntegrable f MeasureTheory.volume p q)
    (hz : ∀ t, t ∉ Set.Icc a T → f t = 0) :
    Real.sqrt (Real.exp 1) / Real.pi * ‖∫ t, f t‖ ≤
      3711 / 10000 * L ^ 2 * Real.sqrt (centeredMass r c a T f / L ^ 3) := by
  have hd : 0 < c + (a - r) := by linarith only [hp]
  have hne := pow_ne_zero 3 (show L ≠ 0 from (by linarith only [hL] : 0 < L).ne')
  apply log_mean_scale (mul_div_cancel₀ _ hne).symm
  exact
    (norm_integral_sq_le_centeredMass hr ha hd hf hz).trans
      (mul_le_mul_of_nonneg_right (log_mass_ratio hL hT hr ha hp hq) (centeredMass_nonneg hd.le f))

/-- Given a real target F and an absolute error at most D for its
approximation by sqrt(e)/π times the real part of a complex number z,
replace that real part by the norm of z. This separates the analytic
approximation from the calculation of the coefficient. -/
private theorem abs_le_amp {F D : ℝ} {z : ℂ}
    (he : |F - Real.sqrt (Real.exp 1) / Real.pi * z.re| ≤ D) :
    |F| ≤ D + Real.sqrt (Real.exp 1) / Real.pi * ‖z‖ := by
  have hp : 0 ≤ Real.sqrt (Real.exp 1) / Real.pi := div_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le
  have h := (abs_sub_abs_le_abs_sub F (Real.sqrt (Real.exp 1) / Real.pi * z.re)).trans he
  rw [abs_mul, abs_of_nonneg hp] at h
  linarith only [h, mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) hp]

/-- Suppose L ≥ 50, T = exp(L/2), 0 < r ≤ 1/2, and (a,c) is (0,3/2)
or (2,0). Let f be locally interval integrable and supported in [a,T].
If sqrt(e)/π times the real part of its integral approximates F within D,
then |F| ≤ D + 0.3711 L² sqrt(W/L³) for the centered mass W.
Verify both endpoint conditions and apply the common norm bound. -/
theorem abs_le_centeredMass {a T L r c F D : ℝ} {f : ℝ → ℂ} (hL : 50 ≤ L)
    (hT : T = Real.exp (L / 2)) (hr : 0 < r) (hr' : r ≤ 1 / 2)
    (hac : (a = 0 ∧ c = 3 / 2) ∨ (a = 2 ∧ c = 0))
    (hf : ∀ p q, IntervalIntegrable f MeasureTheory.volume p q)
    (hz : ∀ t, t ∉ Set.Icc a T → f t = 0)
    (he : |F - Real.sqrt (Real.exp 1) / Real.pi * (∫ t, f t).re| ≤ D) :
    |F| ≤ D + 3711 / 10000 * L ^ 2 * Real.sqrt (centeredMass r c a T f / L ^ 3) := by
  apply (abs_le_amp he).trans
  apply add_le_add le_rfl
  have hc : a ≤ T ∧ 1 ≤ c + (a - r) ∧ c + r ≤ 2 := by
    rcases hac with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      exact
        ⟨by linarith only [hT, exp_half_lower hL, h₁], by linarith only [h₁, h₂, hr'], by
          linarith only [h₂, hr']⟩
  exact norm_le_centeredMass hL hT hr hc.1 hc.2.1 hc.2.2 hf hz

end PseudoPrime.Analysis
