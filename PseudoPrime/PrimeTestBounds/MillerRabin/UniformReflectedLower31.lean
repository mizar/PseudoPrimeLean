/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterReflectedFiniteMoments
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterMomentLower0
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterMomentLower1

import PseudoPrime.Analysis.LogTaylorBounds

/-! # Reflected finite sum through 31 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Reuse the first seventeen lower inverse-power endpoints. -/
private def endpoints : List ℚ :=
  (quarterMomentPower0 ++ quarterMomentPower1.take 7).map (fun u ↦ u - 1 / 1000000000000)

/-- The cutoff-31 support is the first seventeen existing Euler rows.
Check this identity once before evaluating the six moments. -/
private theorem center_rows31 : centerRowsBelow 31 = centerRows0.take 17 := by
  let keep : EulerCenterRow → Bool := fun r ↦ decide (r.p ^ (r.k + 1) ≤ 31)
  have hlen : 17 ≤ centerRows0.length := by decide +kernel
  have htake : centerRows50000.take 17 = centerRows0.take 17 := by
    simp only [centerRows50000, List.append_assoc, List.take_append_of_le_length hlen]
  have hall : (centerRows0.take 17).all keep = true := by decide +kernel
  have hhead := List.filter_eq_self.mpr (fun r hr ↦ List.all_eq_true.mp hall r hr)
  have hnone : ((centerRows50000.drop 17).filter keep).isEmpty := by decide +kernel
  have htail := List.isEmpty_iff.mp hnone
  change centerRows50000.filter keep = centerRows0.take 17
  calc
    _ = ((centerRows50000.take 17).filter keep) ++ ((centerRows50000.drop 17).filter keep) := by
      rw [← List.filter_append, List.take_append_drop]
    _ = _ := by rw [htake, hhead, htail, List.append_nil]

/-- On the finite prefix through 31 the reused endpoints pass the power checker. -/
private theorem endpoints_checked :
    quarterMomentLowerCheck (centerRows0.take 17) endpoints = true := by decide +kernel

/-- The checked prime-power prefix gives the degree-0 moment lower endpoint. -/
private theorem moment0 :
    (101706 / 100000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, quarterMangoldtMoment 0 n := by
  have h :=
    quarter_moment_prefix_lower (by decide : 31 ≤ 50000) endpoints 0
      (center_rows31.symm ▸ quarter_moment_lower_check_sound endpoints_checked)
  have hn :
    (101706 / 100000 : ℚ) ≤
      (List.zipWith (fun r u ↦ r.lo * (((r.k + 1 : ℕ) : ℚ) * r.lo) ^ 0 * u) (centerRows0.take 17)
          endpoints).sum := by
    decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hn
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hr ⊢
  rw [center_rows31] at h
  exact hr.trans h

/-- The checked prime-power prefix gives the degree-1 moment lower endpoint. -/
private theorem moment1 :
    (165960 / 100000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, quarterMangoldtMoment 1 n := by
  have h :=
    quarter_moment_prefix_lower (by decide : 31 ≤ 50000) endpoints 1
      (center_rows31.symm ▸ quarter_moment_lower_check_sound endpoints_checked)
  have hn :
    (165960 / 100000 : ℚ) ≤
      (List.zipWith (fun r u ↦ r.lo * (((r.k + 1 : ℕ) : ℚ) * r.lo) ^ 1 * u) (centerRows0.take 17)
          endpoints).sum := by
    decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hn
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hr ⊢
  rw [center_rows31] at h
  exact hr.trans h

/-- The checked prime-power prefix gives the degree-2 moment lower endpoint. -/
private theorem moment2 :
    (336440 / 100000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, quarterMangoldtMoment 2 n := by
  have h :=
    quarter_moment_prefix_lower (by decide : 31 ≤ 50000) endpoints 2
      (center_rows31.symm ▸ quarter_moment_lower_check_sound endpoints_checked)
  have hn :
    (336440 / 100000 : ℚ) ≤
      (List.zipWith (fun r u ↦ r.lo * (((r.k + 1 : ℕ) : ℚ) * r.lo) ^ 2 * u) (centerRows0.take 17)
          endpoints).sum := by
    decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hn
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hr ⊢
  rw [center_rows31] at h
  exact hr.trans h

/-- The checked prime-power prefix gives the degree-3 moment lower endpoint. -/
private theorem moment3 :
    (793115 / 100000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, quarterMangoldtMoment 3 n := by
  have h :=
    quarter_moment_prefix_lower (by decide : 31 ≤ 50000) endpoints 3
      (center_rows31.symm ▸ quarter_moment_lower_check_sound endpoints_checked)
  have hn :
    (793115 / 100000 : ℚ) ≤
      (List.zipWith (fun r u ↦ r.lo * (((r.k + 1 : ℕ) : ℚ) * r.lo) ^ 3 * u) (centerRows0.take 17)
          endpoints).sum := by
    decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hn
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hr ⊢
  rw [center_rows31] at h
  exact hr.trans h

/-- The checked prime-power prefix gives the degree-4 moment lower endpoint. -/
private theorem moment4 :
    (2059998 / 100000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, quarterMangoldtMoment 4 n := by
  have h :=
    quarter_moment_prefix_lower (by decide : 31 ≤ 50000) endpoints 4
      (center_rows31.symm ▸ quarter_moment_lower_check_sound endpoints_checked)
  have hn :
    (2059998 / 100000 : ℚ) ≤
      (List.zipWith (fun r u ↦ r.lo * (((r.k + 1 : ℕ) : ℚ) * r.lo) ^ 4 * u) (centerRows0.take 17)
          endpoints).sum := by
    decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hn
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hr ⊢
  rw [center_rows31] at h
  exact hr.trans h

/-- The checked prime-power prefix gives the degree-5 moment lower endpoint. -/
private theorem moment5 :
    (5697710 / 100000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, quarterMangoldtMoment 5 n := by
  have h :=
    quarter_moment_prefix_lower (by decide : 31 ≤ 50000) endpoints 5
      (center_rows31.symm ▸ quarter_moment_lower_check_sound endpoints_checked)
  have hn :
    (5697710 / 100000 : ℚ) ≤
      (List.zipWith (fun r u ↦ r.lo * (((r.k + 1 : ℕ) : ℚ) * r.lo) ^ 5 * u) (centerRows0.take 17)
          endpoints).sum := by
    decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hn
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hr ⊢
  rw [center_rows31] at h
  exact hr.trans h

/-- Evaluate the polynomial of the six cutoff-31 moment lower bounds. -/
@[expose]
public noncomputable def uniformPrefixPoly31 (z : ℝ) : ℝ :=
  1 * z ^ 5 * (101706 / 100000) + 5 * z ^ 4 * (165960 / 100000) + 10 * z ^ 3 * (336440 / 100000) +
    10 * z ^ 2 * (793115 / 100000) +
    5 * z ^ 1 * (2059998 / 100000) +
    1 * z ^ 0 * (5697710 / 100000)

/-- The polynomial evaluated at a nonnegative lower coordinate bounds the
actual finite binomial expression through 31. -/
private theorem prefix_polynomial_lower {z Z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ Z) :
    uniformPrefixPoly31 z ≤
      ∑ j ∈ Finset.range 6,
        ((Nat.choose 5 j : ℕ) : ℝ) * Z ^ (5 - j) *
          ∑ n ∈ Finset.Ioc 0 31, quarterMangoldtMoment j n := by
  have hz' := hz0.trans hz
  have h0 := mul_le_mul (pow_le_pow_left₀ hz0 hz 5) moment0 (by norm_num only) (pow_nonneg hz' _)
  have h1 := mul_le_mul (pow_le_pow_left₀ hz0 hz 4) moment1 (by norm_num only) (pow_nonneg hz' _)
  have h2 := mul_le_mul (pow_le_pow_left₀ hz0 hz 3) moment2 (by norm_num only) (pow_nonneg hz' _)
  have h3 := mul_le_mul (pow_le_pow_left₀ hz0 hz 2) moment3 (by norm_num only) (pow_nonneg hz' _)
  have h4 := mul_le_mul (pow_le_pow_left₀ hz0 hz 1) moment4 (by norm_num only) (pow_nonneg hz' _)
  have h5 := mul_le_mul (pow_le_pow_left₀ hz0 hz 0) moment5 (by norm_num only) (pow_nonneg hz' _)
  norm_num only [uniformPrefixPoly31, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose,
    Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat, pow_zero, pow_one, mul_one, add_zero,
    zero_add] at h0 h1 h2 h3 h4 h5 ⊢
  linarith only [h0, h1, h2, h3, h4, h5]

/-- Inverting a checked logarithm inequality bounds the shared exponential from below. -/
private theorem exp_lower : (2348741 / 40000000 : ℝ) ≤ Real.exp (-((27 / 25 : ℝ) * (21 / 8))) := by
  have h :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck (40000000 / 2348741) 5 32 (567 / 200) 3 = true by
          decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  have hx := Real.exp_le_exp.mpr (neg_le_neg h)
  rw [Real.exp_neg (Real.log (40000000 / 2348741)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 40000000 / 2348741)] at hx
  norm_num only at hx ⊢
  exact hx

/-- Transfer a certified inverse power and coordinate lower bound to the
cutoff-31 reflected finite sum at any scale at least one. -/
public theorem reflected_lower_of_bounds {x W Z D : ℝ} (hx : 1 ≤ x) (hW : 0 ≤ W) (hZ : 0 ≤ Z)
    (hw : W ≤ x ^ (-(27 / 25 : ℝ))) (hz : Z ≤ (21 / 8 : ℝ) + Real.log x)
    (hD : D ≤ (27 / 25 : ℝ) ^ 5 / 120 * (2348741 / 40000000) * W * uniformPrefixPoly31 Z) :
    D ≤ ∑ n ∈ Finset.Ioc 0 31, refinedDualWeight x n := by
  have ha : (0 : ℝ) ≤ (27 / 25 : ℝ) ^ 5 / 120 := by norm_num only
  have he := mul_le_mul_of_nonneg_left exp_lower ha
  have hs := mul_le_mul he hw hW (mul_nonneg ha (Real.exp_pos _).le)
  have hP : 0 ≤ uniformPrefixPoly31 Z := by
    dsimp only [uniformPrefixPoly31]
    positivity
  rw [quarter_reflected_finite_moments hx]
  exact hD.trans (mul_le_mul hs (prefix_polynomial_lower hZ hz) hP (by positivity))

/-- The cutoff-31 moment prefix gives the reflected lower input at scale 46. -/
public theorem uniform_reflected_lower46 :
    (4470 / 10000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, refinedDualWeight 46 n := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 46 6 32 (3828641 / 1000000) 5 = true by
          decide +kernel)).1
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 46 (160037420 / 10000000000) 1
              27 25 =
            true
          by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    reflected_lower_of_bounds (by norm_num only) (by norm_num only) (by norm_num only) hp
      (show (6453641 / 1000000 : ℝ) ≤ (21 / 8 : ℝ) + Real.log 46 by linarith only [hl])
      (by norm_num only [uniformPrefixPoly31])

/-- The cutoff-31 moment prefix gives the reflected lower input at scale 52. -/
public theorem uniform_reflected_lower52 :
    (4209 / 10000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, refinedDualWeight 52 n := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 52 6 32 (3951243 / 1000000) 5 = true by
          decide +kernel)).1
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 52 (140189791 / 10000000000) 1
              27 25 =
            true
          by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    reflected_lower_of_bounds (by norm_num only) (by norm_num only) (by norm_num only) hp
      (show (6576243 / 1000000 : ℝ) ≤ (21 / 8 : ℝ) + Real.log 52 by linarith only [hl])
      (by norm_num only [uniformPrefixPoly31])

/-- The cutoff-31 moment prefix gives the reflected lower input at scale 56. -/
public theorem uniform_reflected_lower56 :
    (4057 / 10000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, refinedDualWeight 56 n := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 56 7 48 (4025351 / 1000000) 5 = true by
          decide +kernel)).1
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 56 (129406750 / 10000000000) 1
              27 25 =
            true
          by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    reflected_lower_of_bounds (by norm_num only) (by norm_num only) (by norm_num only) hp
      (show (6650351 / 1000000 : ℝ) ≤ (21 / 8 : ℝ) + Real.log 56 by linarith only [hl])
      (by norm_num only [uniformPrefixPoly31])

/-- The cutoff-31 moment prefix gives the reflected lower input at scale 59. -/
public theorem uniform_reflected_lower59 :
    (3952 / 10000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, refinedDualWeight 59 n := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 59 7 48 (4077537 / 1000000) 5 = true by
          decide +kernel)).1
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 59 (122315030 / 10000000000) 1
              27 25 =
            true
          by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    reflected_lower_of_bounds (by norm_num only) (by norm_num only) (by norm_num only) hp
      (show (6702537 / 1000000 : ℝ) ≤ (21 / 8 : ℝ) + Real.log 59 by linarith only [hl])
      (by norm_num only [uniformPrefixPoly31])

/-- The cutoff-31 moment prefix gives the reflected lower input at scale 66. -/
public theorem uniform_reflected_lower66 :
    (3734 / 10000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, refinedDualWeight 66 n := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 66 7 48 (4189654 / 1000000) 5 = true by
          decide +kernel)).1
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 66 (108365876 / 10000000000) 1
              27 25 =
            true
          by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    reflected_lower_of_bounds (by norm_num only) (by norm_num only) (by norm_num only) hp
      (show (6814654 / 1000000 : ℝ) ≤ (21 / 8 : ℝ) + Real.log 66 by linarith only [hl])
      (by norm_num only [uniformPrefixPoly31])

/-- The cutoff-31 moment prefix gives the reflected lower input at scale 72. -/
public theorem uniform_reflected_lower72 :
    (3571 / 10000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, refinedDualWeight 72 n := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 72 7 48 (4276666 / 1000000) 5 = true by
          decide +kernel)).1
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 72 (98646323 / 10000000000) 1
              27 25 =
            true
          by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    reflected_lower_of_bounds (by norm_num only) (by norm_num only) (by norm_num only) hp
      (show (6901666 / 1000000 : ℝ) ≤ (21 / 8 : ℝ) + Real.log 72 by linarith only [hl])
      (by norm_num only [uniformPrefixPoly31])

/-- The cutoff-31 moment prefix gives the reflected lower input at scale 82. -/
public theorem uniform_reflected_lower82 :
    (3338 / 10000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, refinedDualWeight 82 n := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 82 7 48 (4406719 / 1000000) 5 = true by
          decide +kernel)).1
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 82 (85719778 / 10000000000) 1
              27 25 =
            true
          by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    reflected_lower_of_bounds (by norm_num only) (by norm_num only) (by norm_num only) hp
      (show (7031719 / 1000000 : ℝ) ≤ (21 / 8 : ℝ) + Real.log 82 by linarith only [hl])
      (by norm_num only [uniformPrefixPoly31])

/-- The cutoff-31 moment prefix gives the reflected lower input at scale 96. -/
public theorem uniform_reflected_lower96 :
    (3072 / 10000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, refinedDualWeight 96 n := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 96 7 48 (4564348 / 1000000) 5 = true by
          decide +kernel)).1
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 96 (72301460 / 10000000000) 1
              27 25 =
            true
          by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    reflected_lower_of_bounds (by norm_num only) (by norm_num only) (by norm_num only) hp
      (show (7189348 / 1000000 : ℝ) ≤ (21 / 8 : ℝ) + Real.log 96 by linarith only [hl])
      (by norm_num only [uniformPrefixPoly31])

/-- The cutoff-31 moment prefix gives the reflected lower input at scale 97. -/
public theorem uniform_reflected_lower97 :
    (3055 / 10000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, refinedDualWeight 97 n := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 97 7 48 (4574710 / 1000000) 5 = true by
          decide +kernel)).1
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 97 (71496787 / 10000000000) 1
              27 25 =
            true
          by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    reflected_lower_of_bounds (by norm_num only) (by norm_num only) (by norm_num only) hp
      (show (7199710 / 1000000 : ℝ) ≤ (21 / 8 : ℝ) + Real.log 97 by linarith only [hl])
      (by norm_num only [uniformPrefixPoly31])

/-- The cutoff-31 moment prefix gives the reflected lower input at scale 109. -/
public theorem uniform_reflected_lower109 :
    (287 / 1000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, refinedDualWeight 109 n := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 109 7 48 (4691347 / 1000000) 5 = true by
          decide +kernel)).1
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 109 (63034655 / 10000000000) 1
              27 25 =
            true
          by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    reflected_lower_of_bounds (by norm_num only) (by norm_num only) (by norm_num only) hp
      (show (7316347 / 1000000 : ℝ) ≤ (21 / 8 : ℝ) + Real.log 109 by linarith only [hl])
      (by norm_num only [uniformPrefixPoly31])

/-- The cutoff-31 moment prefix gives the reflected lower input at scale 141. -/
public theorem uniform_reflected_lower141 :
    (2493 / 10000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, refinedDualWeight 141 n := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 141 7 48 (4948759 / 1000000) 6 = true by
          decide +kernel)).1
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 141 (47735706 / 10000000000) 1
              27 25 =
            true
          by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    reflected_lower_of_bounds (by norm_num only) (by norm_num only) (by norm_num only) hp
      (show (7573759 / 1000000 : ℝ) ≤ (21 / 8 : ℝ) + Real.log 141 by linarith only [hl])
      (by norm_num only [uniformPrefixPoly31])

/-- The cutoff-31 moment prefix gives the reflected lower input at scale 184. -/
public theorem uniform_reflected_lower184 :
    (2147 / 10000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, refinedDualWeight 184 n := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 184 8 48 (5214935 / 1000000) 6 = true by
          decide +kernel)).1
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 184 (35809375 / 10000000000) 1
              27 25 =
            true
          by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    reflected_lower_of_bounds (by norm_num only) (by norm_num only) (by norm_num only) hp
      (show (7839935 / 1000000 : ℝ) ≤ (21 / 8 : ℝ) + Real.log 184 by linarith only [hl])
      (by norm_num only [uniformPrefixPoly31])

/-- The cutoff-31 moment prefix gives the reflected lower input at scale 243. -/
public theorem uniform_reflected_lower243 :
    (1830 / 10000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, refinedDualWeight 243 n := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 243 8 48 (5493061 / 1000000) 8 = true by
          decide +kernel)).1
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 243 (26518272 / 10000000000) 1
              27 25 =
            true
          by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    reflected_lower_of_bounds (by norm_num only) (by norm_num only) (by norm_num only) hp
      (show (8118061 / 1000000 : ℝ) ≤ (21 / 8 : ℝ) + Real.log 243 by linarith only [hl])
      (by norm_num only [uniformPrefixPoly31])

/-- The cutoff-31 moment prefix gives the reflected lower input at scale 292. -/
public theorem uniform_reflected_lower292 :
    (1643 / 10000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, refinedDualWeight 292 n := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 292 8 48 (5676753 / 1000000) 8 = true by
          decide +kernel)).1
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 292 (21746357 / 10000000000) 1
              27 25 =
            true
          by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    reflected_lower_of_bounds (by norm_num only) (by norm_num only) (by norm_num only) hp
      (show (8301753 / 1000000 : ℝ) ≤ (21 / 8 : ℝ) + Real.log 292 by linarith only [hl])
      (by norm_num only [uniformPrefixPoly31])

/-- The cutoff-31 moment prefix gives the reflected lower input at scale 328. -/
public theorem uniform_reflected_lower328 :
    (1534 / 10000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, refinedDualWeight 328 n := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 328 8 48 (5793013 / 1000000) 8 = true by
          decide +kernel)).1
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 328 (19180337 / 10000000000) 1
              27 25 =
            true
          by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    reflected_lower_of_bounds (by norm_num only) (by norm_num only) (by norm_num only) hp
      (show (8418013 / 1000000 : ℝ) ≤ (21 / 8 : ℝ) + Real.log 328 by linarith only [hl])
      (by norm_num only [uniformPrefixPoly31])

/-- The cutoff-31 moment prefix gives the reflected lower input at scale 350. -/
public theorem uniform_reflected_lower350 :
    (1476 / 10000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, refinedDualWeight 350 n := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 350 8 48 (5857933 / 1000000) 8 = true by
          decide +kernel)).1
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 350 (17881605 / 10000000000) 1
              27 25 =
            true
          by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    reflected_lower_of_bounds (by norm_num only) (by norm_num only) (by norm_num only) hp
      (show (8482933 / 1000000 : ℝ) ≤ (21 / 8 : ℝ) + Real.log 350 by linarith only [hl])
      (by norm_num only [uniformPrefixPoly31])

/-- The cutoff-31 moment prefix gives the reflected lower input at scale 378. -/
public theorem uniform_reflected_lower378 :
    (1409 / 10000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, refinedDualWeight 378 n := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 378 9 48 (5934894 / 1000000) 8 = true by
          decide +kernel)).1
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 378 (16455415 / 10000000000) 1
              27 25 =
            true
          by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    reflected_lower_of_bounds (by norm_num only) (by norm_num only) (by norm_num only) hp
      (show (8559894 / 1000000 : ℝ) ≤ (21 / 8 : ℝ) + Real.log 378 by linarith only [hl])
      (by norm_num only [uniformPrefixPoly31])

/-- The cutoff-31 moment prefix gives the reflected lower input at scale 411. -/
public theorem uniform_reflected_lower411 :
    (1340 / 10000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, refinedDualWeight 411 n := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 411 9 48 (6018593 / 1000000) 8 = true by
          decide +kernel)).1
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 411 (15033179 / 10000000000) 1
              27 25 =
            true
          by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    reflected_lower_of_bounds (by norm_num only) (by norm_num only) (by norm_num only) hp
      (show (8643593 / 1000000 : ℝ) ≤ (21 / 8 : ℝ) + Real.log 411 by linarith only [hl])
      (by norm_num only [uniformPrefixPoly31])

/-- The cutoff-31 moment prefix gives the reflected lower input at scale 499. -/
public theorem uniform_reflected_lower499 :
    (1190 / 10000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, refinedDualWeight 499 n := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 499 10 48 (6212606 / 1000000) 8 = true by
          decide +kernel)).1
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 499 (12191339 / 10000000000) 1
              27 25 =
            true
          by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    reflected_lower_of_bounds (by norm_num only) (by norm_num only) (by norm_num only) hp
      (show (8837606 / 1000000 : ℝ) ≤ (21 / 8 : ℝ) + Real.log 499 by linarith only [hl])
      (by norm_num only [uniformPrefixPoly31])

/-- The cutoff-31 moment prefix gives the reflected lower input at scale 598. -/
public theorem uniform_reflected_lower598 :
    (1064 / 10000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 31, refinedDualWeight 598 n := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 598 10 48 (6393590 / 1000000) 8 = true by
          decide +kernel)).1
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 598 (10026808 / 10000000000) 1
              27 25 =
            true
          by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    reflected_lower_of_bounds (by norm_num only) (by norm_num only) (by norm_num only) hp
      (show (9018590 / 1000000 : ℝ) ≤ (21 / 8 : ℝ) + Real.log 598 by linarith only [hl])
      (by norm_num only [uniformPrefixPoly31])

end PseudoPrime.PrimeTestBounds.MillerRabin
