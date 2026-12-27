/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevShift
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevTentScale
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Smoothing and amplitude constants on the full logarithmic ray -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- After putting R = sqrt(x)/L⁴, the variation of the smoothed
signal is at most RL/16 for L ≥ 60 and R ≥ 100. Expand around the
two lower endpoints and keep the product of the increments. -/
private theorem tent_variation {L R : ℝ} (hL : 60 ≤ L) (hr : 100 ≤ R) :
    (3 * (R / 64) + 1) * (L + 1) + 2 ≤ R * L / 16 := by
  linarith only [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hr), hL, hr]

/-- On the logarithmic ray the width in x units satisfies
h exp(L) = exp(L/2)/(64 L⁴). Clear the positive denominators
and use the exponential doubling identity. -/
private theorem tentStep_mul_exp {L : ℝ} (hL : 60 ≤ L) :
    tentStep L * Real.exp L = Real.exp (L / 2) / L ^ 4 / 64 := by
  have hp : 0 < L := by linarith only [hL]
  have hd := pow_pos hp 4
  have hn : (0 : ℝ) < 64 := by norm_num only
  have he : Real.exp L = Real.exp (L / 2) ^ 2 := by rw [sq, ← Real.exp_add, add_halves]
  rw [tentStep, div_mul_eq_mul_div, div_div, he,
    div_eq_div_iff (mul_pos hn (mul_pos (Real.exp_pos _) hd)).ne' (mul_pos hd hn).ne']
  ring

/-- The arithmetic variation estimate at the prescribed step
is bounded by exp(L/2)/(16 L³) whenever L ≥ 60. The exponential
lower bound dominates both endpoint costs in the real interval. -/
theorem tent_arithmetic_le {L : ℝ} (hL : 60 ≤ L) :
    (3 * tentStep L * Real.exp L + 1) * (L + 1) + 2 ≤ Real.exp (L / 2) / (16 * L ^ 3) := by
  have hp : 0 < L := by linarith only [hL]
  have hr := (le_div_iff₀ (pow_pos hp 4)).mpr (tent_exp_lower hL)
  rw [mul_assoc 3, tentStep_mul_exp hL]
  refine (tent_variation hL hr).trans_eq ?_
  rw [div_mul_eq_mul_div, div_div,
    div_eq_div_iff (mul_pos (pow_pos hp 4) (by norm_num only)).ne'
      (mul_pos (by norm_num only) (pow_pos hp 3)).ne']
  ring

/-- At L ≥ 60 the small positive displacement is below 1/2,
as needed for the absolutely convergent real integral under RH. -/
theorem tent_displacement {L : ℝ} (hL : 60 ≤ L) : 0 < 1 / L ∧ 1 / L < 1 / 2 := by
  have hp : 0 < L := by linarith only [hL]
  rw [div_lt_div_iff₀ hp zero_lt_two]
  exact ⟨one_div_pos.mpr hp, by linarith only [hL]⟩

/-- The two factors from the short segments cost at most 21/20.
Use 0 < h ≤ 1/64, b < 1 and the bound for exp(2h). -/
private theorem tent_exp_short {L : ℝ} (hL : 60 ≤ L) :
    Real.exp ((1 / 2 + 1 / L) * tentStep L) ^ 2 ≤ 21 / 20 := by
  obtain ⟨hp, hu⟩ := tentStep_bounds hL
  have hb : 1 / 2 + 1 / L ≤ 1 := by linarith only [(tent_displacement hL).2]
  have he := mul_le_of_le_one_left hp.le hb
  rw [sq, ← Real.exp_add]
  have hd := add_le_add he he
  rw [← two_mul (tentStep L)] at hd
  refine (Real.exp_le_exp.mpr hd).trans ?_
  linarith only [exp_tent_growth hp.le (by linarith only [hu]), hu]

/-- The numerator on the long segment is bounded by 11/4 times
exp(L/2). Evaluate bL = L/2+1 and absorb one unit using the lower
bound on exp(L/2). -/
private theorem tent_exp_long {L : ℝ} (hL : 60 ≤ L) :
    Real.exp ((1 / 2 + 1 / L) * L) + 1 ≤ 11 / 4 * Real.exp (L / 2) := by
  have hp : 0 < L := by linarith only [hL]
  have hz : 100 ≤ Real.exp (L / 2) :=
    (le_mul_of_one_le_right (by norm_num only : (0 : ℝ) ≤ 100)
          (one_le_pow₀ (by linarith only [hL]))).trans
      (tent_exp_lower hL)
  have he : (1 / 2 + 1 / L) * L = L / 2 + 1 := by
    rw [add_mul, one_div L, inv_mul_cancel₀ hp.ne']
    ring
  rw [he, Real.exp_add]
  linarith only [hz, mul_le_mul_of_nonneg_left Real.exp_one_lt_d9.le (Real.exp_pos (L / 2)).le]

/-- For L ≥ 60 the common amplitude at displacement 1/L and the
prescribed step is at most exp(L/2)/2. Combine the two segment
bounds with 2π > 6. -/
theorem tent_amplitude_le {L : ℝ} (hL : 60 ≤ L) :
    Analysis.tentAmplitude (1 / 2 + 1 / L) (tentStep L) L ≤ Real.exp (L / 2) / 2 := by
  have hp := (Real.exp_pos (L / 2)).le
  have he :=
    mul_le_mul_of_nonneg (tent_exp_short hL) (tent_exp_long hL) (sq_nonneg _)
      (mul_nonneg (by norm_num only) hp)
  rw [Analysis.tentAmplitude, div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul,
    div_le_iff₀ (mul_pos zero_lt_two Real.pi_pos)]
  linarith only [he, mul_le_mul_of_nonneg_right Real.pi_gt_three.le hp, hp]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
