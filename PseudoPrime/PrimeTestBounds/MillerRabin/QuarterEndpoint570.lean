/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterAbel570
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterDensity570
import PseudoPrime.LLS.ClippedLogShiftPrincipalBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Centered endpoint error for the section 31 principal weight -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At the arithmetic cutoff the logarithmic derivative of the weight is -443/350
times the weight. The fifth power, exponential, and inverse square root each contribute. -/
theorem quarter_cutoff_deriv_570 {X : ℝ} (hx : 0 < X) :
    X * deriv (quarterWeight570 X) X = -(443 / 350) * quarterWeight570 X X := by
  rw [quarter_log_deriv_570 hx hx]
  unfold quarterWeight570 quarterFactor570 quarterCoord570
  simp only [div_self hx.ne', Real.log_one, sub_zero]
  ring

/-- For r at least 278 under RH, the endpoint term in the centered Abel identity
has absolute value less than 1/40. The bound includes the factor four from the cutoff sum. -/
theorem quarter_endpoint_error_570 {r : ℝ} (hr : 278 ≤ r) (hRH : RiemannHypothesis) :
    let X := r ^ 2
    let E :=
      AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum X -
        (X - Real.log (2 * Real.pi) * Real.log X)
    |4 * (X * deriv (quarterWeight570 X) X) * E| < 1 / 40 := by
  intro X E
  have hr0 : 0 < r := by linarith only [hr]
  have hx : 0 < X := sq_pos_of_pos hr0
  have hx1 : 1 ≤ X :=
    (by norm_num only : (1 : ℝ) ≤ 278 ^ 2).trans (pow_le_pow_left₀ (by norm_num only) hr 2)
  have he := LLS.clippedShiftError_abs_le hRH (x := 1) (u := X) zero_lt_one hx.le
  simp only [LLS.clippedShiftError, one_mul, div_one, Analysis.positiveLogRatio_eq_log hx1] at he
  have hE : |E| ≤ r / 20 + 21 / 20 := by
    dsimp only [E, X] at he ⊢
    rw [Real.sqrt_sq hr0.le] at he
    convert he using 2; ring
  have hw : quarterWeight570 X X = (quarterKernel570.transform 1).re / r := by
    rw [quarterKernel570, LLS.PaperStatements.rationalPole_transform _ _ _ _ zero_lt_one,
      Complex.ofReal_re]
    simp only [quarterWeight570, div_self hx.ne', Real.log_one, sub_zero,
      Analysis.rationalPoleProfile]
    dsimp only [X]
    rw [Real.sqrt_sq hr0.le]
    norm_num only [Nat.factorial, Nat.reduceMul, Nat.reduceSub, Nat.cast_ofNat]
    ring_nf
    simp only [and_self, ite_true, mul_assoc]
  obtain ⟨hlo, hhi⟩ := quarter_unit_weight_570
  have hz : 0 ≤ (quarterKernel570.transform 1).re := by linarith only [hlo]
  rw [quarter_cutoff_deriv_570 hx, hw, abs_mul, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (div_nonneg hz hr0.le)]
  norm_num only [abs_div]
  have hm := mul_le_mul hhi.le hE (abs_nonneg E) (by norm_num only)
  rw [← mul_div_assoc, ← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ hr0]
  linarith only [hm, hr]

/-- Under RH, replacing the residual endpoint by its certified absolute bound
leaves only the combined remainder integrals to estimate for radii at least 278. -/
theorem quarter_integral_lower_570 {r : ℝ} (hr : 278 ≤ r) (hRH : RiemannHypothesis) :
    let X := r ^ 2
    let B := X * Real.exp (14 / 5)
    let W := quarterWeight570 X
    let P := fun t ↦ t * deriv W t
    let S := fun n : ℕ ↦ (quarterKernel570.summand (1 : DirichletCharacter ℂ 1) X n).re
    let c := Real.log (2 * Real.pi)
    let E := fun t ↦ AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum t - (t - c * Real.log t)
    4 * (∫ t in (1 : ℝ)..X, W t) - (∫ t in (1 : ℝ)..B, W t) +
              (4 * (∫ t in (1 : ℝ)..X, E t * deriv P t) - (∫ t in (1 : ℝ)..B, E t * deriv P t)) +
              4 * W X * (Chebyshev.psi X - X + c) -
            3 * P 1 +
          3 * (1 - c) * W 1 -
        1 / 40 <
      4 * (∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, S n) - (∑' n : ℕ, S n) := by
  intro X B W P S c E
  have hx : 1 ≤ X :=
    (by norm_num only : (1 : ℝ) ≤ 278 ^ 2).trans (pow_le_pow_left₀ (by norm_num only) hr 2)
  have he := (abs_lt.mp (quarter_endpoint_error_570 hr hRH)).2
  rw [quarter_centered_difference_570 hx]
  dsimp only [X, B, W, P, S, c, E] at *
  linarith only [he]

end PseudoPrime.PrimeTestBounds.MillerRabin
