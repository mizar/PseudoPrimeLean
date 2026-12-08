/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedGlobalWitness
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleScalar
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

/-- Under GRH, odd composites with logarithm between eight and `5.9 * 10 ^ 7`
have a prime strong Miller–Rabin witness below `0.270061` times
the squared logarithm. The endpoint comparison uses rational enclosures. -/
theorem refined_finite_270061 {n : ℕ} (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime) (hL : 8 ≤ Real.log n)
    (hU : Real.log n ≤ 5.9 * 10 ^ 7) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.270061 * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.270061 : ℚ) : ℝ) = 0.270061 := by norm_num only
  rw [← hcast]
  refine
      finite_witness_of_enclosures (i := 34) (x := 0.476) (j := 34) (y := 0.477) (k := 3) (z :=
        0.540) (r := 0.519673936233096069634004332) hGRH hn ho hc ?_ hL hU ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ <;>
    norm_num only [hcast, finiteExpPoly, max_def, ite_true, ite_false]

/-- Under GRH, odd composites with logarithm between eight and `2.1 * 10 ^ 8`
have a prime strong Miller–Rabin witness below `0.2700612` times
the squared logarithm. The endpoint comparison uses rational enclosures. -/
theorem refined_finite_2700612 {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 8 ≤ Real.log n) (hU : Real.log n ≤ 2.1 * 10 ^ 8) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.2700612 * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcast : ((0.2700612 : ℚ) : ℝ) = 0.2700612 := by norm_num only
  rw [← hcast]
  refine
      finite_witness_of_enclosures (i := 37) (x := 0.016) (j := 37) (y := 0.017) (k := 3) (z :=
        0.611) (r := 0.519674128661414123316267302) hGRH hn ho hc ?_ hL hU ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  have hcast : ((0.27006127589074 : ℚ) : ℝ) = 0.27006127589074 := by norm_num only
  rw [← hcast]
  refine
      finite_witness_of_enclosures (i := 56) (x := 0.725) (j := 56) (y := 0.726) (k := 4) (z :=
        0.038) (r := 0.519674201679032745113042980) hGRH hn ho hc ?_ hL hU ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ <;>
    norm_num only [hcast, finiteExpPoly, max_def, ite_true, ite_false]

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

end PseudoPrime.PrimeTestBounds.MillerRabin
