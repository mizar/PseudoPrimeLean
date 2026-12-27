/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedGlobalWitness
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevPsiLogMain235RH
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevPsiLogRemainderBounds235
import PseudoPrime.Analysis.ExplicitLogSqrtAbsorption
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleScalar
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineExactNorm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Certified finite endpoints of the refined Miller–Rabin witness bound -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The degree-six exponential polynomial used in the endpoint enclosures.
It is evaluated only at rational residuals in the unit interval. -/
private noncomputable def finiteExpPoly (x : ℝ) : ℝ :=
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720

/-- Combine lower bounds at one and at the residual to bound the exponential
of the integer-plus-residual cutoff from below. -/
private theorem finite_exp_lower (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (2.7182818283 : ℝ) ^ k * finiteExpPoly x ≤ Real.exp ((k : ℝ) + x) := by
  have h := Real.sum_le_exp_of_nonneg hx 7
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_succ,
    Nat.factorial_zero] at h
  have hp : 0 ≤ finiteExpPoly x := by
    unfold finiteExpPoly
    linarith only [hx, pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5,
      pow_nonneg hx 6]
  rw [Real.exp_add, show (k : ℝ) = (k : ℝ) * 1 by rw [mul_one], Real.exp_natCast_mul]
  exact
    mul_le_mul (pow_le_pow_left₀ (by norm_num only) Real.exp_one_gt_d9.le k)
      (by
        unfold finiteExpPoly; linarith only [h])
      hp (pow_nonneg (Real.exp_nonneg _) _)

/-- At a residual between zero and one, the seventh-order Taylor remainder
gives an upper enclosure using the rational upper bound on `exp 1`. -/
private theorem finite_exp_upper (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    Real.exp ((k : ℝ) + x) ≤ (2.7182818286 : ℝ) ^ k * (finiteExpPoly x + x ^ 7 * (8 / 35280)) := by
  have h := Real.exp_bound' hx hx₁ (n := 7) (by decide)
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_succ,
    Nat.factorial_zero] at h
  rw [Real.exp_add, show (k : ℝ) = (k : ℝ) * 1 by rw [mul_one], Real.exp_natCast_mul]
  exact
    mul_le_mul (pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_d9.le k)
      (by
        unfold finiteExpPoly; linarith only [h])
      (Real.exp_nonneg _) (pow_nonneg (by norm_num only) _)

/-- Three rational exponential comparisons and a root enclosure certify
the signed comparison at a finite endpoint and hence on its prefix. -/
private theorem finite_witness_of_enclosures {n : ℕ} {c : ℚ} {U r x y z : ℝ} {i j k : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hCoeff : (0.270061 : ℝ) ≤ c) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ U)
    (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z) (hz₁ : z ≤ 1) (hLo : 28.25 ≤ (i : ℝ) + x)
    (hPeak : (j : ℝ) + y ≤ 57.1124)
    (hExpLo : (2.7182818286 : ℝ) ^ i * (finiteExpPoly x + x ^ 7 * (8 / 35280)) ≤ (c : ℝ) * U ^ 2)
    (hExpHi : (c : ℝ) * U ^ 2 ≤ (2.7182818283 : ℝ) ^ j * finiteExpPoly y)
    (hExpLog : (2.7182818286 : ℝ) ^ k * (finiteExpPoly z + z ^ 7 * (8 / 35280)) ≤ (i : ℝ) + x)
    (hr : 0 ≤ r) (hrc : r ^ 2 ≤ c)
    (hGap :
      -153.42 + 0.001 + 0.05455035675 * (((j : ℝ) + y) * ((j : ℝ) + y - ((k : ℝ) + z))) +
          3.286 * max (50 - ((i : ℝ) + x)) 0 <
        (10937248049524429650639079311813681 / 5120000000000000000000000000000000 : ℝ) *
          (1.28285503593182889755 * r - 2 / 3) *
          U) :
    ∃ p : ℕ,
      p.Prime ∧ (p : ℝ) < c * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hc₀ : (0 : ℝ) < c := (by norm_num only : (0 : ℝ) < 0.270061).trans_le hCoeff
  have hU₀ : 0 < U := (by norm_num only : (0 : ℝ) < 8).trans_le (hL.trans hU)
  have hX : 0 < (c : ℝ) * U ^ 2 := mul_pos hc₀ (sq_pos_of_pos hU₀)
  have hlo := (Real.le_log_iff_exp_le hX).mpr ((finite_exp_upper i hx hx₁).trans hExpLo)
  have hhi := (Real.log_le_iff_le_exp hX).mpr (hExpHi.trans (finite_exp_lower j hy))
  have hs := hLo.trans hlo
  have hEll :=
    (Real.le_log_iff_exp_le (by linarith only [hs])).mpr
      (((finite_exp_upper k hz hz₁).trans hExpLog).trans hlo)
  have hFactor := refined_mid_factor_le_of_bounds hs hlo hhi hEll
  have hN : 0 ≤ ∫ u : ℝ, refinedSplineLinear u ^ 2 := by
    rw [refined_spline_norm_exact]
    norm_num only
  apply refined_witness_through_endpoint hGRH hn ho hc hCoeff hL hU (hhi.trans hPeak)
  refine refined_scaled_gap_of_root_lower hc₀ hU₀ hN hr hrc (hFactor.trans_lt ?_)
  rw [refined_spline_norm_exact]
  exact hGap

/-- Under GRH, odd composites with logarithm between eight and `2 * 10 ^ 12`
have a prime strong Miller–Rabin witness below `0.2700612758902` times
the squared logarithm. The endpoint comparison uses rational enclosures. -/
theorem refined_finite_2700612758902 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 2 * 10 ^ 12) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.2700612758902 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.2700612758902 : ℚ) : ℝ) = 0.2700612758902 := by norm_num only
  rw [← hcast]
  refine
      finite_witness_of_enclosures (i := 55) (x := 0.339) (j := 55) (y := 0.340) (k := 4) (z :=
        0.013) (r := 0.519674201678513188823491213) hGRH hn ho hc ?_ hL hU ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ <;>
    norm_num only [hcast, finiteExpPoly, max_def, ite_true, ite_false]

/-- At logarithmic cutoff `S`, this Chebyshev deficit budget combines the
explicit main term with the existing remainder bound. It feeds the jump
correction in the finite and intermediate Miller–Rabin bounds. -/
@[expose]
noncomputable def refinedPsiBudget (S : ℝ) : ℝ :=
  let a := S / 2 - Real.log (5 * S / 6)
  (a ^ 2 + 2 * a + 2 + 5 * S / 6) / (2 * Real.pi) + 0.532

/-- Under RH, at a positive cutoff whose logarithm is at least 23.5, the
normalized absolute Chebyshev error is bounded by the main term and remainder. -/
theorem refined_psi_budget_le (hRH : RiemannHypothesis) {X : ℝ} (hX : 0 < X)
    (hS : 47 / 2 ≤ Real.log X) :
    |Chebyshev.psi X - X| / Real.sqrt X ≤ refinedPsiBudget (Real.log X) := by
  have herr := AnalyticNumberTheory.RiemannZeta.psi_error_main_remainder235 hRH hS
  have hrest := AnalyticNumberTheory.RiemannZeta.scale235_remainder_le hS
  dsimp only at herr hrest
  rw [Real.exp_half, Real.exp_log hX] at herr
  rw [Real.exp_half, Real.exp_log hX] at hrest
  dsimp only [refinedPsiBudget]
  linarith only [herr, hrest]

end PseudoPrime.PrimeTestBounds.MillerRabin
