/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A square-root lower bound from one even moment -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- A putative upper bound (25p)^2 ≤ Wk controls the one-step
factor 2(W/k)(fp)^2 by the square of the lower mass (2/35)Wf.
Multiply by k and use the rational slack 2/625 < 4/1225. -/
private theorem phase_square_small {W p f : ℝ} {k : ℕ} (hw : 0 ≤ W) (hk : 0 < k)
    (hs : (25 * p) ^ 2 ≤ W * k) : 2 * (W / k) * (f * p) ^ 2 ≤ (2 / 35 * W * f) ^ 2 := by
  have hp : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn := mul_nonneg hw (sq_nonneg f)
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left hs hn, mul_nonneg (sq_nonneg (W * f)) hp.le]

/-- If D ≤ 2(W/k)^k and k ≥ 1, then D(fp)^(2k) is at most
(2(W/k)(fp)^2)^k. Absorb the leading 2 before taking the k-th
power. No numeric exponent has to be evaluated. -/
private theorem phase_power_upper {W D b : ℝ} {k : ℕ} (hw : 0 ≤ W) (hk : 0 < k)
    (hd : D ≤ 2 * (W / k) ^ k) : D * b ^ (k * 2) ≤ (2 * (W / k) * b ^ 2) ^ k := by
  have h₂ : (2 : ℝ) ≤ 2 ^ k := by
    exact (pow_one (2 : ℝ)).symm.le.trans (pow_le_pow_right₀ one_le_two hk)
  rw [Nat.mul_comm k 2, pow_mul, mul_pow (2 * (W / k)), mul_pow 2]
  exact
    mul_le_mul_of_nonneg_right
      (hd.trans (mul_le_mul_of_nonneg_right h₂ (pow_nonneg (div_nonneg hw (Nat.cast_nonneg _)) k)))
      (pow_nonneg (sq_nonneg b) k)

/-- Let W,f,p be nonnegative, 1 ≤ k, D ≤ 2(W/k)^k and
Q ≥ (2/35)Wf. If Q^(2k) < D(fp)^(2k), then p > √(Wk)/25.
Use monotonicity of powers in the contrapositive so the argument
is uniform in k, including very large values. -/
theorem phase_mass_lt {W f p Q D : ℝ} {k : ℕ} (hw : 0 ≤ W) (hf : 0 ≤ f) (hp : 0 ≤ p) (hk : 0 < k)
    (hd : D ≤ 2 * (W / k) ^ k) (hb : 2 / 35 * W * f ≤ Q)
    (hm : Q ^ (k * 2) < D * (f * p) ^ (k * 2)) : Real.sqrt (W * k) / 25 < p := by
  rw [div_lt_iff₀ (by norm_num only : (0 : ℝ) < 25), mul_comm p,
    Real.sqrt_lt (mul_nonneg hw (Nat.cast_nonneg _)) (mul_nonneg (by norm_num only) hp)]
  apply lt_of_not_ge
  intro hs
  have h₀ := mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 2 / 35) hw) hf
  have h := (phase_square_small (f := f) hw hk hs).trans (pow_le_pow_left₀ h₀ hb 2)
  have ha := hm.trans_le (phase_power_upper hw hk hd)
  rw [Nat.mul_comm k 2, pow_mul] at ha
  exact
    ha.not_ge
      (pow_le_pow_left₀
        (mul_nonneg (mul_nonneg zero_le_two (div_nonneg hw (Nat.cast_nonneg _))) (sq_nonneg _)) h k)

end PseudoPrime.Analysis
