/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Explicit constants for wide and narrow exponential rays -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For L ≥ 60 the exponential exp(L/2) dominates 2¹⁹ L⁴.
Use the tangent bound for log at 64 and an explicit upper bound
for log 2. This controls the jump term at the shortest ray scale. -/
theorem ray_exp_lower {L : ℝ} (hl : 60 ≤ L) : 524288 * L ^ 4 ≤ Real.exp (L / 2) := by
  have hp : 0 < L := by linarith only [hl]
  have h := Real.log_le_sub_one_of_pos (div_pos hp (by norm_num only : (0 : ℝ) < 2 ^ 6))
  rw [Real.log_div hp.ne' (pow_ne_zero _ (by norm_num only)), Real.log_pow] at h
  rw [show (524288 : ℝ) = 2 ^ 19 by norm_num only, ←
    Real.log_le_iff_le_exp (mul_pos (pow_pos zero_lt_two 19) (pow_pos hp 4)),
    Real.log_mul (pow_ne_zero _ zero_lt_two.ne') (pow_ne_zero _ hp.ne'), Real.log_pow, Real.log_pow]
  norm_num only [Nat.cast_ofNat] at h ⊢
  linarith only [hl, h, Real.log_two_lt_d9]

/-- For T ≥ 10⁹ the root mean square of exp(2v)−1 at rate T−1
is at most 2.8284272/T. Compare both factors to a fixed fraction
of T and square, so only rational arithmetic is required. -/
theorem ray_root_factor {T : ℝ} (ht : 1000000000 ≤ T) :
    Real.sqrt (8 / ((T - 5) * (T - 3))) ≤ 2.8284272 / T := by
  have h0 : 0 < T := by linarith only [ht]
  have h5 : 0 < T - 5 := by linarith only [ht]
  have h3 : 0 < T - 3 := by linarith only [ht]
  rw [Real.sqrt_le_iff, div_pow]
  refine ⟨div_nonneg (by norm_num only) h0.le, ?_⟩
  rw [div_le_div_iff₀ (mul_pos h5 h3) (pow_pos h0 2)]
  have hh :=
    mul_le_mul (by linarith only [ht] : 0.999999995 * T ≤ T - 5)
      (by linarith only [ht] : 0.999999995 * T ≤ T - 3) (mul_nonneg (by norm_num only) h0.le) h5.le
  linarith only [hh, sq_nonneg T]

/-- Let X ≥ 10⁹, L ≥ 60, X ≥ 2¹⁹ L⁴ and X ≤ T ≤ XL⁴. After
multiplying by the common positive denominator XT, the two error
terms fit the coefficient 1.414216. Bound the jump by X²L/2¹⁹
and absorb the remaining rounding term using X²L ≥ 10⁹. -/
private theorem ray_constant_scaled {L X T : ℝ} (hl : 60 ≤ L) (hx : 1000000000 ≤ X)
    (he : 524288 * L ^ 4 ≤ X) (hu : T ≤ X * L ^ 4) :
    L * T + (X ^ 2 * L + 1) / 2 * 2.8284272 ≤ 1.414216 * X * L * X := by
  have h0 : 0 ≤ X := by linarith only [hx]
  have hj : 524288 * T ≤ X ^ 2 := by linarith only [hu, mul_le_mul_of_nonneg_left he h0]
  have hs : 1000000000 ≤ X ^ 2 * L := by
    have hs1 := le_mul_of_one_le_right h0 (by linarith only [hx] : 1 ≤ X)
    have hs2 := le_mul_of_one_le_right (sq_nonneg X) (by linarith only [hl] : 1 ≤ L)
    linarith only [hx, hs1, hs2]
  linarith only [mul_le_mul_of_nonneg_right hj (by linarith only [hl] : 0 ≤ L), hs]

/-- For X ≥ 10⁹, L ≥ 60, X ≥ 2¹⁹ L⁴ and X ≤ T ≤ XL⁴, the two
terms of the reverse error are at most 1.414216 XL/T. Apply the
rational root bound, then clear the two positive denominators.
This permits a continuous choice of scale on the full interval. -/
theorem ray_constant {L X T : ℝ} (hl : 60 ≤ L) (hx : 1000000000 ≤ X) (he : 524288 * L ^ 4 ≤ X)
    (ht : X ≤ T) (hu : T ≤ X * L ^ 4) :
    L / X + (X ^ 2 * L + 1) / 2 / X * Real.sqrt (8 / ((T - 5) * (T - 3))) ≤
      1.414216 * X * L / T := by
  have h0 : 0 < X := by linarith only [hx]
  have hp := h0.trans_le ht
  have hb :=
    div_nonneg
      (div_nonneg
        (add_nonneg (mul_nonneg (sq_nonneg X) (by linarith only [hl] : 0 ≤ L)) zero_le_one)
        zero_le_two)
      h0.le
  apply (add_le_add_right (mul_le_mul_of_nonneg_left (ray_root_factor (hx.trans ht)) hb) _).trans
  rw [div_mul_div_comm, mul_comm X T, ← div_div, ← add_div, div_le_div_iff₀ h0 hp, add_mul,
    div_mul_cancel₀ _ hp.ne']
  exact ray_constant_scaled hl hx he hu

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
