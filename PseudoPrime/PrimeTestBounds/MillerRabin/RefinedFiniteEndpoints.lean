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

/-- Under GRH, odd composites with logarithm between eight and `6.07 * 10 ^ 7`
have a prime strong Miller–Rabin witness below `0.270061` times
the squared logarithm. The endpoint comparison uses rational enclosures. -/
private theorem refined_finite_270061_initial {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 6.07 * 10 ^ 7) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.270061 * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.270061 : ℚ) : ℝ) = 0.270061 := by norm_num only
  rw [← hcast]
  refine
      finite_witness_of_enclosures (i := 34) (x := 0.5338) (j := 34) (y := 0.5339) (k := 3) (z :=
        0.5419) (r := 0.519673936233096069634004332) hGRH hn ho hc ?_ hL hU ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ <;>
    norm_num only [hcast, finiteExpPoly, max_def, ite_true, ite_false]

/-- Under GRH, odd composites with logarithm between eight and `2.16 * 10 ^ 8`
have a prime strong Miller–Rabin witness below `0.2700612` times
the squared logarithm. The endpoint comparison uses rational enclosures. -/
private theorem refined_finite_2700612_initial {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 2.16 * 10 ^ 8) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.2700612 * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.2700612 : ℚ) : ℝ) = 0.2700612 := by norm_num only
  rw [← hcast]
  refine
      finite_witness_of_enclosures (i := 37) (x := 0.0724) (j := 37) (y := 0.0725) (k := 3) (z :=
        0.6128) (r := 0.519674128661414123316267302) hGRH hn ho hc ?_ hL hU ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ <;>
    norm_num only [hcast, finiteExpPoly, max_def, ite_true, ite_false]

/-- Under GRH, odd composites with logarithm between eight and `6 * 10 ^ 8`
have a prime strong Miller–Rabin witness below `0.27006125` times
the squared logarithm. The endpoint comparison uses rational enclosures. -/
theorem refined_finite_27006125 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 6 * 10 ^ 8) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.27006125 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.27006125 : ℚ) : ℝ) = 0.27006125 := by norm_num only
  rw [← hcast]
  refine
      finite_witness_of_enclosures (i := 39) (x := 0.115) (j := 39) (y := 0.116) (k := 3) (z :=
        0.666) (r := 0.519674176768482503361331776) hGRH hn ho hc ?_ hL hU ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ <;>
    norm_num only [hcast, finiteExpPoly, max_def, ite_true, ite_false]

/-- Under GRH, odd composites with logarithm between eight and `2.5 * 10 ^ 9`
have a prime strong Miller–Rabin witness below `0.27006127` times
the squared logarithm. The endpoint comparison uses rational enclosures. -/
theorem refined_finite_27006127 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 2.5 * 10 ^ 9) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.27006127 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.27006127 : ℚ) : ℝ) = 0.27006127 := by norm_num only
  rw [← hcast]
  refine
      finite_witness_of_enclosures (i := 41) (x := 0.970) (j := 41) (y := 0.971) (k := 3) (z :=
        0.736) (r := 0.519674196011308608441924751) hGRH hn ho hc ?_ hL hU ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ <;>
    norm_num only [hcast, finiteExpPoly, max_def, ite_true, ite_false]

/-- Under GRH, odd composites with logarithm between eight and `1.45 * 10 ^ 10`
have a prime strong Miller–Rabin witness below `0.270061275` times
the squared logarithm. The endpoint comparison uses rational enclosures. -/
theorem refined_finite_270061275 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 1.45 * 10 ^ 10) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.270061275 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.270061275 : ℚ) : ℝ) = 0.270061275 := by norm_num only
  rw [← hcast]
  refine
      finite_witness_of_enclosures (i := 45) (x := 0.485) (j := 45) (y := 0.486) (k := 3) (z :=
        0.817) (r := 0.519674200822015023378389095) hGRH hn ho hc ?_ hL hU ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ <;>
    norm_num only [hcast, finiteExpPoly, max_def, ite_true, ite_false]

/-- Under GRH, odd composites with logarithm between eight and `5.1 * 10 ^ 11`
have a prime strong Miller–Rabin witness below `0.27006127588` times
the squared logarithm. The endpoint comparison uses rational enclosures. -/
theorem refined_finite_27006127588 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 5.1 * 10 ^ 11) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.27006127588 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.27006127588 : ℚ) : ℝ) = 0.27006127588 := by norm_num only
  rw [← hcast]
  refine
      finite_witness_of_enclosures (i := 52) (x := 0.606) (j := 52) (y := 0.607) (k := 3) (z :=
        0.962) (r := 0.519674201668699347798526929) hGRH hn ho hc ?_ hL hU ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ <;>
    norm_num only [hcast, finiteExpPoly, max_def, ite_true, ite_false]

/-- Under GRH, odd composites with logarithm between eight and `1.7 * 10 ^ 12`
have a prime strong Miller–Rabin witness below `0.2700612758898` times
the squared logarithm. The endpoint comparison uses rational enclosures. -/
theorem refined_finite_2700612758898 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 1.7 * 10 ^ 12) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.2700612758898 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.2700612758898 : ℚ) : ℝ) = 0.2700612758898 := by norm_num only
  rw [← hcast]
  refine
      finite_witness_of_enclosures (i := 55) (x := 0.014) (j := 55) (y := 0.015) (k := 4) (z :=
        0.007) (r := 0.519674201678128332312711791) hGRH hn ho hc ?_ hL hU ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ <;>
    norm_num only [hcast, finiteExpPoly, max_def, ite_true, ite_false]

/-- Under GRH, odd composites with logarithm between eight and `1.8 * 10 ^ 12`
have a prime strong Miller–Rabin witness below `0.27006127589` times
the squared logarithm. The endpoint comparison uses rational enclosures. -/
theorem refined_finite_27006127589 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 1.8 * 10 ^ 12) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.27006127589 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.27006127589 : ℚ) : ℝ) = 0.27006127589 := by norm_num only
  rw [← hcast]
  refine
      finite_witness_of_enclosures (i := 55) (x := 0.128) (j := 55) (y := 0.129) (k := 4) (z :=
        0.009) (r := 0.519674201678320760568101538) hGRH hn ho hc ?_ hL hU ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ <;>
    norm_num only [hcast, finiteExpPoly, max_def, ite_true, ite_false]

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

/-- Under GRH, odd composites with logarithm between eight and `2.5 * 10 ^ 12`
have a prime strong Miller–Rabin witness below `0.2700612758905` times
the squared logarithm. The endpoint comparison uses rational enclosures. -/
theorem refined_finite_2700612758905 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 2.5 * 10 ^ 12) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.2700612758905 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.2700612758905 : ℚ) : ℝ) = 0.2700612758905 := by norm_num only
  rw [← hcast]
  refine
      finite_witness_of_enclosures (i := 55) (x := 0.785) (j := 55) (y := 0.786) (k := 4) (z :=
        0.021) (r := 0.519674201678801831206575592) hGRH hn ho hc ?_ hL hU ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ <;>
    norm_num only [hcast, finiteExpPoly, max_def, ite_true, ite_false]

/-- Under GRH, odd composites with logarithm between eight and `3.4 * 10 ^ 12`
have a prime strong Miller–Rabin witness below `0.2700612758907` times
the squared logarithm. The endpoint comparison uses rational enclosures. -/
theorem refined_finite_2700612758907 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 3.4 * 10 ^ 12) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.2700612758907 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.2700612758907 : ℚ) : ℝ) = 0.2700612758907 := by norm_num only
  rw [← hcast]
  refine
      finite_witness_of_enclosures (i := 56) (x := 0.400) (j := 56) (y := 0.401) (k := 4) (z :=
        0.032) (r := 0.519674201678994259461965089) hGRH hn ho hc ?_ hL hU ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ <;>
    norm_num only [hcast, finiteExpPoly, max_def, ite_true, ite_false]

/-- Under GRH the refined prefix through log four trillion uses coefficient
0.270061275890734. The comparison reuses the endpoint enclosures at that scale. -/
theorem refined_finite_270061275890734 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 4 * 10 ^ 12) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.270061275890734 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.270061275890734 : ℚ) : ℝ) = 0.270061275890734 := by norm_num only
  rw [← hcast]
  refine
      finite_witness_of_enclosures (i := 56) (x := 0.725) (j := 56) (y := 0.726) (k := 4) (z :=
        0.038) (r := 0.519674201679026972265381296) hGRH hn ho hc ?_ hL hU ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ <;>
    norm_num only [hcast, finiteExpPoly, max_def, ite_true, ite_false]

/-- Under GRH, odd composites with logarithm between eight and `4 * 10 ^ 12`
have a prime strong Miller–Rabin witness below `0.27006127589074` times
the squared logarithm. The endpoint comparison uses rational enclosures. -/
theorem refined_finite_27006127589074 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 4 * 10 ^ 12) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.27006127589074 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  obtain ⟨p, hp, hb, hf⟩ := refined_finite_270061275890734 hGRH hn ho hc hL hU
  exact ⟨p, hp, hb.trans_le (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)), hf⟩

/-- The witness at the smallest coefficient for the shared logarithmic
endpoint remains strict at every larger coefficient. -/
private theorem finite_witness_of_stronger {n : ℕ} {c : ℝ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 1.7 * 10 ^ 12)
    (hCoeff : 0.2700612758898 ≤ c) :
    ∃ p : ℕ,
      p.Prime ∧ (p : ℝ) < c * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  obtain ⟨p, hp, hb, hf⟩ := refined_finite_2700612758898 hGRH hn ho hc hL hU
  exact ⟨p, hp, hb.trans_le (mul_le_mul_of_nonneg_right hCoeff (sq_nonneg _)), hf⟩

/-- For odd composites under GRH with logarithm between eight and
`1.7 * 10 ^ 12`, a prime strong Miller–Rabin witness lies strictly below
`0.2700612758898217516112` times the squared logarithm by coefficient comparison. -/
theorem refined_finite_2700612758898217516112 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 1.7 * 10 ^ 12) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.2700612758898217516112 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) :=
  finite_witness_of_stronger hGRH hn ho hc hL hU (by norm_num only)

/-- For odd composites under GRH with logarithm between eight and
`1.7 * 10 ^ 12`, a prime strong Miller–Rabin witness lies strictly below
`0.270061275889821752` times the squared logarithm by coefficient comparison. -/
theorem refined_finite_270061275889821752 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 1.7 * 10 ^ 12) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.270061275889821752 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) :=
  finite_witness_of_stronger hGRH hn ho hc hL hU (by norm_num only)

/-- For odd composites under GRH with logarithm between eight and
`1.7 * 10 ^ 12`, a prime strong Miller–Rabin witness lies strictly below
`0.27006127588982176` times the squared logarithm by coefficient comparison. -/
theorem refined_finite_27006127588982176 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 1.7 * 10 ^ 12) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.27006127588982176 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) :=
  finite_witness_of_stronger hGRH hn ho hc hL hU (by norm_num only)

/-- For odd composites under GRH with logarithm between eight and
`1.7 * 10 ^ 12`, a prime strong Miller–Rabin witness lies strictly below
`0.2700612758898218` times the squared logarithm by coefficient comparison. -/
theorem refined_finite_2700612758898218 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 1.7 * 10 ^ 12) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.2700612758898218 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) :=
  finite_witness_of_stronger hGRH hn ho hc hL hU (by norm_num only)

/-- For odd composites under GRH with logarithm between eight and
`1.7 * 10 ^ 12`, a prime strong Miller–Rabin witness lies strictly below
`0.270061275889822` times the squared logarithm by coefficient comparison. -/
theorem refined_finite_270061275889822 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 1.7 * 10 ^ 12) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.270061275889822 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) :=
  finite_witness_of_stronger hGRH hn ho hc hL hU (by norm_num only)

/-- For odd composites under GRH with logarithm between eight and
`1.7 * 10 ^ 12`, a prime strong Miller–Rabin witness lies strictly below
`0.27006127588983` times the squared logarithm by coefficient comparison. -/
theorem refined_finite_27006127588983 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 1.7 * 10 ^ 12) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.27006127588983 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) :=
  finite_witness_of_stronger hGRH hn ho hc hL hU (by norm_num only)

/-- For odd composites under GRH with logarithm between eight and
`1.7 * 10 ^ 12`, a prime strong Miller–Rabin witness lies strictly below
`0.2700612758899` times the squared logarithm by coefficient comparison. -/
theorem refined_finite_2700612758899 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 1.7 * 10 ^ 12) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.2700612758899 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) :=
  finite_witness_of_stronger hGRH hn ho hc hL hU (by norm_num only)

/-- Enclose the signed and continuous errors when the jump uses a constant
one-sided Chebyshev deficit. A lower enclosure of the logarithmic cutoff
controls both the conductor term and the exponentially decaying term. -/
private theorem finite_psi_error_le {S lo B : ℝ} (hlo : lo ≤ S) (hlo₀ : 34 ≤ lo) :
    (-153.949 + 3.164 * max (50 - S) 0) + (0.38 + 156 * Real.exp (-S / 2) + 1.371 * B) ≤
      -153.569 + 0.002 + 3.164 * max (50 - lo) 0 + 1.371 * B := by
  have hS : 34 ≤ S := hlo₀.trans hlo
  have hK :=
    mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_left hlo 50) (le_refl (0 : ℝ)))
      (by norm_num only : (0 : ℝ) ≤ 3.164)
  have hpow : (131072 : ℝ) ≤ Real.exp (S / 2) := by
    calc
      _ = (2 : ℝ) ^ 17 := by norm_num only
      _ ≤ Real.exp 1 ^ 17 := pow_le_pow_left₀ (by norm_num only) Real.exp_one_gt_two.le 17
      _ = Real.exp 17 := by rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hS])
  have hExp : Real.exp (-S / 2) ≤ (1 : ℝ) / 131072 := by
    rw [neg_div, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num only) hpow
  linarith only [hK, hExp]

/-- The tangent inequality for log bounds the change in the cutoff from
the upper endpoint, with a slope controlled by the positive lower endpoint. -/
private theorem cutoff_log_lower_near_end {c A L U : ℝ} (hc : 0 < c) (hA : 0 < A) (hL : A ≤ L)
    (hU : L ≤ U) : Real.log (c * U ^ 2) - (2 / A) * (U - L) ≤ Real.log (c * L ^ 2) := by
  have hL₀ := hA.trans_le hL
  have hU₀ := hL₀.trans_le hU
  have hlog := Real.log_le_sub_one_of_pos (div_pos hU₀ hL₀)
  rw [Real.log_div hU₀.ne' hL₀.ne'] at hlog
  have hdiv : U / L - 1 ≤ (U - L) / A :=
    calc
      U / L - 1 = (U - L) / L := by rw [sub_div, div_self hL₀.ne']
      _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr hU) hA hL
  rw [Real.log_mul hc.ne' (pow_ne_zero _ hU₀.ne'), Real.log_mul hc.ne' (pow_ne_zero _ hL₀.ne'),
    Real.log_pow, Real.log_pow, Nat.cast_ofNat, div_mul_eq_mul_div, mul_div_assoc]
  linarith only [hlog.trans hdiv]

/-- Connect an existing finite witness bound to a longer interval using
one-sided Chebyshev data. The slope budget pays for the cutoff logarithm
and a linearly larger permitted deficit away from the upper endpoint. -/
private theorem finite_witness_extend_of_psi {n : ℕ} {c : ℚ} {A U r B rate x y : ℝ} {i j : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hCoeff : (0.270061 : ℝ) ≤ c) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ U)
    (hB : 0 ≤ B) (hRate : 0 ≤ rate) (hA : 0 < A)
    (hOld :
      Real.log n ≤ A →
        ∃ p : ℕ,
          p.Prime ∧ (p : ℝ) < c * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n))
    (hpsi :
      ∀ L : ℝ,
        A ≤ L →
          L ≤ U →
            let X := (c : ℝ) * L ^ 2
            X - (B + rate * (U - L)) * Real.sqrt X ≤ Chebyshev.psi X)
    (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hLo : 34 ≤ (i : ℝ) + x)
    (hExpLo : (2.7182818286 : ℝ) ^ i * (finiteExpPoly x + x ^ 7 * (8 / 35280)) ≤ (c : ℝ) * A ^ 2)
    (hy : 0 ≤ y) (hy₁ : y ≤ 1)
    (hExpEnd : (2.7182818286 : ℝ) ^ j * (finiteExpPoly y + y ^ 7 * (8 / 35280)) ≤ (c : ℝ) * U ^ 2)
    (hr : 0 ≤ r) (hrc : r ^ 2 ≤ c)
    (hSlope :
      3.164 * (2 / A) + 1.371 * rate ≤
        -(10937248049524429650639079311813681 / 5120000000000000000000000000000000 : ℝ) *
          (1.28285503593182889755 * r - 2 / 3))
    (hGap :
      -153.569 + 0.002 + 3.164 * max (50 - ((j : ℝ) + y)) 0 + 1.371 * B <
        (10937248049524429650639079311813681 / 5120000000000000000000000000000000 : ℝ) *
          (1.28285503593182889755 * r - 2 / 3) *
          U) :
    ∃ p : ℕ,
      p.Prime ∧ (p : ℝ) < c * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  rcases le_or_gt (Real.log n) A with h | h
  · exact hOld h
  let X := (c : ℝ) * Real.log n ^ 2
  let S := Real.log X
  let N := ∫ u : ℝ, refinedSplineLinear u ^ 2
  have hc₀ : (0 : ℝ) < c := (by norm_num only : (0 : ℝ) < 0.270061).trans_le hCoeff
  have hLog : 0 < Real.log n := (by norm_num only : (0 : ℝ) < 8).trans_le hL
  have hX : 0 < X := mul_pos hc₀ (sq_pos_of_pos hLog)
  have hXA : (c : ℝ) * A ^ 2 ≤ X := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le h.le 2) hc₀.le
  have hXU : X ≤ (c : ℝ) * U ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLog.le hU 2) hc₀.le
  have hlo : (i : ℝ) + x ≤ S :=
    (Real.le_log_iff_exp_le hX).mpr (((finite_exp_upper i hx hx₁).trans hExpLo).trans hXA)
  have hEnd :=
    (Real.le_log_iff_exp_le (hX.trans_le hXU)).mpr ((finite_exp_upper j hy hy₁).trans hExpEnd)
  have hDelta := sub_nonneg.mpr hU
  have hD : 0 ≤ (2 / A) * (U - Real.log n) :=
    mul_nonneg (div_nonneg (by norm_num only) hA.le) hDelta
  have hLogShift :=
    (sub_le_sub_right hEnd ((2 / A) * (U - Real.log n))).trans
      (cutoff_log_lower_near_end hc₀ hA h.le hU)
  have hMax : max (50 - S) 0 ≤ max (50 - ((j : ℝ) + y)) 0 + (2 / A) * (U - Real.log n) := by
    apply max_le
    · linarith only [hLogShift, le_max_left (50 - ((j : ℝ) + y)) (0 : ℝ)]
    · exact add_nonneg (le_max_right _ _) hD
  have hS : 28.251 ≤ S := (by norm_num only : (28.251 : ℝ) ≤ 34).trans (hLo.trans hlo)
  have hN₀ : 0 ≤ N := by
    rw [show N = _ from refined_spline_norm_exact]; norm_num only
  have hB' : 0 ≤ B + rate * (U - Real.log n) := add_nonneg hB (mul_nonneg hRate hDelta)
  apply HasRejectingPrime.exists_strict_rat hn (Rat.cast_ne_zero.mp hc₀.ne')
  apply refined_witness_high_of_psi hGRH hn ho hc hCoeff hL hB' hS (hpsi _ h.le hU)
  apply refined_scaled_gap_of_root_lower hc₀ hLog hN₀ hr hrc
  have hErr := finite_psi_error_le (B := B + rate * (U - Real.log n)) (le_refl S) (hLo.trans hlo)
  have hShift := mul_le_mul_of_nonneg_left hMax (by norm_num only : (0 : ℝ) ≤ 3.164)
  have hMove := mul_le_mul_of_nonneg_right hSlope hDelta
  rw [show N = _ from refined_spline_norm_exact]
  linarith only [hErr, hShift, hMove, hGap]

/-- Bound the Chebyshev main term on a logarithmic band by enclosing its
shifted square and the linear term at the top of the band. -/
private theorem finite_psi_main_le {S lo hi ell B : ℝ} (hS : 47 / 2 ≤ S) (hSlo : lo ≤ S)
    (hShi : S ≤ hi) (hell : Real.exp ell ≤ 5 * lo / 6)
    (hbudget : (hi / 2 - ell + 1) ^ 2 + 1 + 5 * hi / 6 ≤ (B - 0.532) * (2 * 3.14159)) :
    let a := S / 2 - Real.log (5 * S / 6)
    (a ^ 2 + 2 * a + 2 + 5 * S / 6) / (2 * Real.pi) ≤ B - 0.532 := by
  have hS₀ : 0 < S := (by norm_num only : (0 : ℝ) < 47 / 2).trans_le hS
  let a := S / 2 - Real.log (5 * S / 6)
  change (a ^ 2 + 2 * a + 2 + 5 * S / 6) / (2 * Real.pi) ≤ B - 0.532
  have ha₀ : 0 ≤ a := by
    have hlog :=
      Real.log_le_log (by linarith only [hS₀] : 0 < 5 * S / 6)
        (by linarith only [hS₀] : 5 * S / 6 ≤ S)
    have hprod := mul_nonneg hS₀.le (by linarith only [hS] : 0 ≤ S - 4)
    have hsqrt : Real.sqrt S ≤ S / 2 :=
      Real.sqrt_le_iff.mpr ⟨by linarith only [hS], by nlinarith only [hprod]⟩
    exact sub_nonneg.mpr (hlog.trans ((Analysis.log_le_sqrt_of_pos hS₀).trans hsqrt))
  have hlog : ell ≤ Real.log (5 * S / 6) :=
    (Real.le_log_iff_exp_le (by linarith only [hS₀] : 0 < 5 * S / 6)).mpr
      (hell.trans (by linarith only [hSlo]))
  have ha : a + 1 ≤ hi / 2 - ell + 1 := by
    dsimp only [a]
    linarith only [hShi, hlog]
  have hsq := pow_le_pow_left₀ (by linarith only [ha₀] : 0 ≤ a + 1) ha 2
  have hB : 0 ≤ B - 0.532 := by
    have hhi₀ := hS₀.trans_le hShi
    nlinarith only [hbudget, hhi₀, sq_nonneg (hi / 2 - ell + 1)]
  have hpi : (2 * 3.14159 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_d20]
  apply (div_le_iff₀ (mul_pos (by norm_num only) Real.pi_pos)).mpr
  have hp := mul_le_mul_of_nonneg_left hpi hB
  nlinarith only [hsq, hShi, hbudget, hp]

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

/-- Enclose the sharp Chebyshev main term on a finite band of logarithmic
cutoffs. The existing remainder bound contributes one five-hundredth to the deficit. -/
private theorem finite_psi_of_sharp_main {c A U B lo hi ell L : ℝ} (hRH : RiemannHypothesis)
    (hc : 0 ≤ c) (hA : 0 ≤ A) (hL : A ≤ L) (hU : L ≤ U) (hlo₀ : 47 / 2 ≤ lo)
    (hlo : Real.exp lo ≤ c * A ^ 2) (hhi : c * U ^ 2 ≤ Real.exp hi)
    (hell : Real.exp ell ≤ 5 * lo / 6)
    (hbudget : (hi / 2 - ell + 1) ^ 2 + 1 + 5 * hi / 6 ≤ (B - 0.532) * (2 * 3.14159)) :
    let X := c * L ^ 2
    X - B * Real.sqrt X ≤ Chebyshev.psi X := by
  let X := c * L ^ 2
  let S := Real.log X
  have hXA : c * A ^ 2 ≤ X := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA hL 2) hc
  have hXU : X ≤ c * U ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hA.trans hL) hU 2) hc
  have hX : 0 < X := (Real.exp_pos lo).trans_le (hlo.trans hXA)
  have hSlo : lo ≤ S := (Real.le_log_iff_exp_le hX).mpr (hlo.trans hXA)
  have hShi : S ≤ hi := (Real.log_le_iff_le_exp hX).mpr (hXU.trans hhi)
  have hS := hlo₀.trans hSlo
  have hmain := finite_psi_main_le hS hSlo hShi hell hbudget
  dsimp only at hmain
  have hbudget' : refinedPsiBudget S ≤ B := by
    dsimp only [refinedPsiBudget]
    linarith only [hmain]
  have habs :=
    (div_le_iff₀ (Real.sqrt_pos.2 hX)).mp ((refined_psi_budget_le hRH hX hS).trans hbudget')
  linarith only [habs, neg_le_abs (Chebyshev.psi X - X)]

/-- Under GRH, odd composites with logarithm between eight and `6.715 * 10 ^ 7`
have a prime strong Miller–Rabin witness below `0.270061` times the squared
logarithm. The extension bounds the existing sharp Chebyshev error on a finite band. -/
theorem refined_finite_270061 {n : ℕ} (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime) (hL : 8 ≤ Real.log n)
    (hU : Real.log n ≤ 6.715 * 10 ^ 7) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.270061 * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.270061 : ℚ) : ℝ) = 0.270061 := by norm_num only
  rw [← hcast]
  refine
    finite_witness_extend_of_psi (i := 34) (x := 0.5338) (j := 34) (y := 0.73576) (A :=
      6.07 * 10 ^ 7) (B := 41.149) (rate := 0) (r := 0.519673936233096069634004332) hGRH hn ho hc ?_
      hL hU ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num only [hcast]
  · norm_num only
  · norm_num only
  · norm_num only
  · simpa only [hcast] using refined_finite_270061_initial hGRH hn ho hc hL
  · intro L hLA hLU
    rw [hcast, zero_mul, add_zero]
    apply
      finite_psi_of_sharp_main (lo := 34 + 0.5338) (hi := 34 + 0.73579) (ell := 3 + 0.35961)
        hGRH.riemann (A := 6.07 * 10 ^ 7) (U := 6.715 * 10 ^ 7) (by norm_num only)
        (by norm_num only) hLA hLU
    · norm_num only
    · exact
        (finite_exp_upper 34 (x := 0.5338) (by norm_num only) (by norm_num only)).trans
          (by norm_num only [finiteExpPoly])
    · refine le_trans ?_ (finite_exp_lower 34 (x := 0.73579) (by norm_num only))
      norm_num only [finiteExpPoly]
    · exact
        (finite_exp_upper 3 (x := 0.35961) (by norm_num only) (by norm_num only)).trans
          (by norm_num only [finiteExpPoly])
    · norm_num only
  all_goals norm_num only [hcast, finiteExpPoly, max_def, ite_true, ite_false]

/-- Under GRH, odd composites with logarithm between eight and `2.41 * 10 ^ 8`
have a prime strong Miller–Rabin witness below `0.2700612` times the squared
logarithm. The extension bounds the existing sharp Chebyshev error on a finite band. -/
theorem refined_finite_2700612 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 2.41 * 10 ^ 8) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.2700612 * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.2700612 : ℚ) : ℝ) = 0.2700612 := by norm_num only
  rw [← hcast]
  refine
    finite_witness_extend_of_psi (i := 37) (x := 0.0724) (j := 37) (y := 0.29150) (A :=
      2.16 * 10 ^ 8) (B := 47.486) (rate := 0) (r := 0.519674128661414123316267302) hGRH hn ho hc ?_
      hL hU ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num only [hcast]
  · norm_num only
  · norm_num only
  · norm_num only
  · simpa only [hcast] using refined_finite_2700612_initial hGRH hn ho hc hL
  · intro L hLA hLU
    rw [hcast, zero_mul, add_zero]
    apply
      finite_psi_of_sharp_main (lo := 37 + 0.0724) (hi := 37 + 0.29152) (ell := 3 + 0.43054)
        hGRH.riemann (A := 2.16 * 10 ^ 8) (U := 2.41 * 10 ^ 8) (by norm_num only) (by norm_num only)
        hLA hLU
    · norm_num only
    · exact
        (finite_exp_upper 37 (x := 0.0724) (by norm_num only) (by norm_num only)).trans
          (by norm_num only [finiteExpPoly])
    · refine le_trans ?_ (finite_exp_lower 37 (x := 0.29152) (by norm_num only))
      norm_num only [finiteExpPoly]
    · exact
        (finite_exp_upper 3 (x := 0.43054) (by norm_num only) (by norm_num only)).trans
          (by norm_num only [finiteExpPoly])
    · norm_num only
  all_goals norm_num only [hcast, finiteExpPoly, max_def, ite_true, ite_false]

/-- Under GRH, the coefficient 0.270061 holds through log 110 million if
the Chebyshev deficit divided by the square root of the cutoff lies below
the displayed affine bound on the remaining interval. -/
theorem refined_finite_270061_of_psi {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 1.1 * 10 ^ 8)
    (hpsi :
      ∀ L : ℝ,
        6.715 * 10 ^ 7 ≤ L →
          L ≤ 1.1 * 10 ^ 8 →
            let X := 0.270061 * L ^ 2
            X - (20.698 + 0.00000046184 * (1.1 * 10 ^ 8 - L)) * Real.sqrt X ≤ Chebyshev.psi X) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.270061 * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.270061 : ℚ) : ℝ) = 0.270061 := by norm_num only
  rw [← hcast]
  refine
    finite_witness_extend_of_psi (i := 34) (x := 0.73576) (j := 35) (y := 0.72286) (A :=
      6.715 * 10 ^ 7) (B := 20.698) (rate := 0.00000046184) (r := 0.519673936233096069634004332)
      hGRH hn ho hc ?_ hL hU ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num only [hcast]
  · norm_num only
  · norm_num only
  · norm_num only
  · simpa only [hcast] using refined_finite_270061 hGRH hn ho hc hL
  · simpa only [hcast] using hpsi
  all_goals norm_num only [hcast, finiteExpPoly, max_def, ite_true, ite_false]

/-- Under GRH, the coefficient 0.2700612 holds through log 380 million if
the Chebyshev deficit divided by the square root of the cutoff lies below
the displayed affine bound on the remaining interval. -/
theorem refined_finite_2700612_of_psi {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 3.8 * 10 ^ 8)
    (hpsi :
      ∀ L : ℝ,
        2.41 * 10 ^ 8 ≤ L →
          L ≤ 3.8 * 10 ^ 8 →
            let X := 0.2700612 * L ^ 2
            X - (29.323 + 0.00000012679 * (3.8 * 10 ^ 8 - L)) * Real.sqrt X ≤ Chebyshev.psi X) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.2700612 * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.2700612 : ℚ) : ℝ) = 0.2700612 := by norm_num only
  rw [← hcast]
  refine
    finite_witness_extend_of_psi (i := 37) (x := 0.29150) (j := 38) (y := 0.20224) (A :=
      2.41 * 10 ^ 8) (B := 29.323) (rate := 0.00000012679) (r := 0.519674128661414123316267302) hGRH
      hn ho hc ?_ hL hU ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num only [hcast]
  · norm_num only
  · norm_num only
  · norm_num only
  · simpa only [hcast] using refined_finite_2700612 hGRH hn ho hc hL
  · simpa only [hcast] using hpsi
  all_goals norm_num only [hcast, finiteExpPoly, max_def, ite_true, ite_false]

end PseudoPrime.PrimeTestBounds.MillerRabin
