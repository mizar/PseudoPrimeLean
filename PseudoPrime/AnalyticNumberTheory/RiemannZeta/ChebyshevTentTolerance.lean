/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevTentScale
public import PseudoPrime.AnalyticNumberTheory.RiemannXi.XiSecant
public import PseudoPrime.AnalyticNumberTheory.RiemannXi.XiSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform mass tolerances for two xi sampling rules -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- At L ≥ 60 the tolerance 1/(16 L⁵) is positive. -/
theorem tentTolerance_pos {L : ℝ} (hL : 60 ≤ L) : 0 < tentTolerance L := by
  exact one_div_pos.mpr (mul_pos (by norm_num only) (pow_pos (by linarith only [hL]) _))

/-- For L ≥ 60, exp applied to the logarithmic height gives
exp(L/2)L¹². This identity avoids a numerical exponential bound
at the top of the interval. -/
private theorem exp_tentHeight {L : ℝ} (hL : 60 ≤ L) :
    Real.exp (tentHeight L) = Real.exp (L / 2) * L ^ 12 := by
  rw [tentHeight, Real.exp_add, show (12 : ℝ) = ((12 : ℕ) : ℝ) from Nat.cast_ofNat.symm,
    Real.exp_natCast_mul, Real.exp_log (by linarith only [hL] : 0 < L)]

/-- Compare the monomials in the tail estimate, using L² ≥ 3600
and cancelling a common nonnegative factor by multiplication. -/
private theorem tent_tail_power {L : ℝ} (hL : 60 ≤ L) :
    130 * (Real.exp (L / 2) * L ^ 4) * (3 * L / 2) * (16 * L ^ 5) ≤ Real.exp (L / 2) * L ^ 12 := by
  have hp : 0 ≤ L := by linarith only [hL]
  have hs : 3120 ≤ L ^ 2 :=
    (show (3120 : ℝ) ≤ 60 ^ 2 from by norm_num only).trans
      (pow_le_pow_left₀ (by norm_num only) hL 2)
  have he := mul_le_mul_of_nonneg_left hs (mul_nonneg (Real.exp_pos (L / 2)).le (pow_nonneg hp 10))
  linarith only [he]

/-- The discarded accuracy requirement above the prescribed
logarithmic height costs at most the same tolerance as below it.
This is a global inequality for L ≥ 60, with no excluded heights. -/
theorem tent_tail_le {L : ℝ} (hL : 60 ≤ L) :
    (tentCutoff L + 2) * tentHeight L * Real.exp (-tentHeight L) ≤ tentTolerance L := by
  have hp : 0 < L := by linarith only [hL]
  have hd : 0 < 16 * L ^ 5 := mul_pos (by norm_num only) (pow_pos hp _)
  have hc : tentCutoff L + 2 ≤ 130 * (Real.exp (L / 2) * L ^ 4) := by
    rw [tentCutoff]
    linarith only [tent_scale_one hL]
  have hs :=
    mul_le_mul_of_nonneg hc (tentHeight_bounds hL).2 (by linarith only [(tentCutoff_bounds hL).1])
      (by linarith only [hL])
  rw [Real.exp_neg, ← div_eq_mul_inv, tentTolerance, div_le_div_iff₀ (Real.exp_pos _) hd, one_mul,
    exp_tentHeight hL]
  exact (mul_le_mul_of_nonneg_right hs hd.le).trans (tent_tail_power hL)

/-- At L ≥ 60 the Poisson mass at 1/L is at most L under RH
throughout the chosen logarithmic height. Use the optimized
bound at 1/2 and absorb the square root with a square. -/
theorem tent_mass_le (hRH : RiemannHypothesis) {L t : ℝ} (hL : 60 ≤ L)
    (ht : Real.log (|t| + 2) ≤ tentHeight L) : RiemannXi.poissonMass (1 / L) t ≤ L := by
  have hp : 0 < L := by linarith only [hL]
  have hb := one_div_le_one_div_of_le zero_lt_two (by linarith only [hL] : 2 ≤ L)
  obtain ⟨hl, hu⟩ := tentHeight_bounds hL
  have hm := RiemannXi.poissonMass_mono hRH (one_div_pos.mpr hp) hb t
  refine hm.trans ((RiemannXi.poissonMass_half_le hRH hl ht).trans ?_)
  linarith only [Real.sq_sqrt (show 0 ≤ tentHeight L from by linarith only [hl]),
    sq_nonneg (Real.sqrt (tentHeight L) - 4), hu, hL]

/-- Parameter for the symmetric difference in the squared radius.
Its square times L is exactly the selected tolerance. -/
noncomputable def tentRadius (L : ℝ) : ℝ :=
  1 / (4 * L ^ 3)

/-- Both radii are positive for L ≥ 60 since the parameter lies
strictly between zero and one. -/
theorem tentRadius_mem {L : ℝ} (hL : 60 ≤ L) : 0 < tentRadius L ∧ tentRadius L < 1 := by
  have he : 1 ≤ L ^ 3 := one_le_pow₀ (by linarith only [hL])
  have hp : 0 < 4 * L ^ 3 := by linarith only [he]
  rw [tentRadius, div_lt_one hp]
  exact ⟨one_div_pos.mpr hp, by linarith only [he]⟩

/-- On the entire real line, including beyond the prescribed
height, the symmetric secant error is at most the Poisson mass
itself under RH. Use r² ≤ 1 and nonnegativity. -/
theorem tent_secant_global (hRH : RiemannHypothesis) {L : ℝ} (hL : 60 ≤ L) (t : ℝ) :
    |RiemannXi.poissonMass (1 / L) t - RiemannXi.xiSecant (1 / L) (tentRadius L) t| ≤
      RiemannXi.poissonMass (1 / L) t := by
  have ha := one_div_pos.mpr (by linarith only [hL] : 0 < L)
  obtain ⟨hr, hu⟩ := tentRadius_mem hL
  refine (RiemannXi.xiSecant_error hRH ha hr hu t).trans ?_
  exact
    mul_le_of_le_one_left (RiemannXi.poissonMass_nonneg hRH ha t)
      ((sq_lt_one_iff_abs_lt_one _).mpr
          (by
            rw [abs_of_pos hr]; exact hu)).le

/-- Under RH the secant computed from two xi norms is within
1/(16 L⁵) of the mass below the prescribed log height at L ≥ 60.
Apply the relative error bound and the uniform mass estimate. -/
theorem tent_secant_le (hRH : RiemannHypothesis) {L t : ℝ} (hL : 60 ≤ L)
    (ht : Real.log (|t| + 2) ≤ tentHeight L) :
    |RiemannXi.poissonMass (1 / L) t - RiemannXi.xiSecant (1 / L) (tentRadius L) t| ≤
      tentTolerance L := by
  have hp : 0 < L := by linarith only [hL]
  obtain ⟨hr, hu⟩ := tentRadius_mem hL
  refine (RiemannXi.xiSecant_error hRH (one_div_pos.mpr hp) hr hu t).trans ?_
  refine (mul_le_mul_of_nonneg_left (tent_mass_le hRH hL ht) (sq_nonneg _)).trans ?_
  rw [tentRadius, div_pow, div_mul_eq_mul_div, tentTolerance,
    div_le_div_iff₀ (sq_pos_of_pos (mul_pos (by norm_num only) (pow_pos hp 3)))
      (mul_pos (by norm_num only) (pow_pos hp 5))]
  exact le_of_eq (by ring)

/-- One node beyond angleCount at L ≥ 60 suffices for the same
accuracy as the symmetric secant throughout the prescribed height
under RH. The angular error is bounded by 512/L⁸. -/
theorem tent_sample_le (hRH : RiemannHypothesis) {L t : ℝ} (hL : 60 ≤ L)
    (ht : Real.log (|t| + 2) ≤ tentHeight L) {n : ℕ}
    (hn : RiemannXi.angleCount (tentHeight L) + 1 ≤ n) :
    |RiemannXi.poissonMass (1 / L) t - RiemannXi.xiSample (1 / L) n t| ≤ tentTolerance L := by
  have hp : 0 < L := by linarith only [hL]
  have he :=
    RiemannXi.xiSample_error_extra hRH (show 4 ≤ L from by linarith only [hL])
      (tentHeight_bounds hL).1 ht hn
  have hc := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 60) hL 3
  have hd := mul_le_mul_of_nonneg_right hc (pow_pos hp 5).le
  refine he.trans ?_
  rw [div_pow, ← mul_div_assoc, tentTolerance,
    div_le_div_iff₀ (pow_pos hp _) (mul_pos (by norm_num only) (pow_pos hp 5))]
  change 2 * 2 ^ 8 * (16 * L ^ 5) ≤ 1 * L ^ 8
  linarith only [hd, (pow_pos hp 5).le]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
