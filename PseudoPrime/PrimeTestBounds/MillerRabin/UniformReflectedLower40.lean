/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterReflectedFiniteMoments
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterMomentLower0
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterMomentLower1
import PseudoPrime.PrimeTestBounds.MillerRabin.Uniform40ConductorMoment
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Reflected finite sum at uniform Korselt cutoff forty -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Reuse the first nineteen lower inverse-power endpoints. -/
private def endpoints : List ℚ :=
  (quarterMomentPower0 ++ quarterMomentPower1.take 9).map (fun u ↦ u - 1 / 1000000000000)

/-- The cutoff-37 support is the first nineteen existing Euler rows.
Check this identity once before evaluating the six moments. -/
private theorem center_rows37 : centerRowsBelow 37 = centerRows0.take 19 := by
  let keep : EulerCenterRow → Bool := fun r ↦ decide (r.p ^ (r.k + 1) ≤ 37)
  have hlen : 19 ≤ centerRows0.length := by decide +kernel
  have htake : centerRows50000.take 19 = centerRows0.take 19 := by
    simp only [centerRows50000, List.append_assoc, List.take_append_of_le_length hlen]
  have hall : (centerRows0.take 19).all keep = true := by decide +kernel
  have hhead := List.filter_eq_self.mpr (fun r hr ↦ List.all_eq_true.mp hall r hr)
  have hnone : ((centerRows50000.drop 19).filter keep).isEmpty := by decide +kernel
  have htail := List.isEmpty_iff.mp hnone
  change centerRows50000.filter keep = centerRows0.take 19
  calc
    _ = ((centerRows50000.take 19).filter keep) ++ ((centerRows50000.drop 19).filter keep) := by
      rw [← List.filter_append, List.take_append_drop]
    _ = _ := by rw [htake, hhead, htail, List.append_nil]

/-- On the finite prefix through 37 the reused endpoints pass the power checker. -/
private theorem endpoints_checked :
    quarterMomentLowerCheck (centerRows0.take 19) endpoints = true := by decide +kernel

/-- The checked prime-power prefix gives the degree-0 moment lower endpoint. -/
private theorem moment0 :
    (103198 / 100000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 37, quarterMangoldtMoment 0 n := by
  have h :=
    quarter_moment_prefix_lower (by decide : 37 ≤ 50000) endpoints 0
      (center_rows37.symm ▸ quarter_moment_lower_check_sound endpoints_checked)
  have hn :
    (103198 / 100000 : ℚ) ≤
      (List.zipWith (fun r u ↦ r.lo * (((r.k + 1 : ℕ) : ℚ) * r.lo) ^ 0 * u) (centerRows0.take 19)
          endpoints).sum := by
    decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hn
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hr ⊢
  rw [center_rows37] at h
  exact hr.trans h

/-- The checked prime-power prefix gives the degree-1 moment lower endpoint. -/
private theorem moment1 :
    (171305 / 100000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 37, quarterMangoldtMoment 1 n := by
  have h :=
    quarter_moment_prefix_lower (by decide : 37 ≤ 50000) endpoints 1
      (center_rows37.symm ▸ quarter_moment_lower_check_sound endpoints_checked)
  have hn :
    (171305 / 100000 : ℚ) ≤
      (List.zipWith (fun r u ↦ r.lo * (((r.k + 1 : ℕ) : ℚ) * r.lo) ^ 1 * u) (centerRows0.take 19)
          endpoints).sum := by
    decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hn
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hr ⊢
  rw [center_rows37] at h
  exact hr.trans h

/-- The checked prime-power prefix gives the degree-2 moment lower endpoint. -/
private theorem moment2 :
    (355596 / 100000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 37, quarterMangoldtMoment 2 n := by
  have h :=
    quarter_moment_prefix_lower (by decide : 37 ≤ 50000) endpoints 2
      (center_rows37.symm ▸ quarter_moment_lower_check_sound endpoints_checked)
  have hn :
    (355596 / 100000 : ℚ) ≤
      (List.zipWith (fun r u ↦ r.lo * (((r.k + 1 : ℕ) : ℚ) * r.lo) ^ 2 * u) (centerRows0.take 19)
          endpoints).sum := by
    decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hn
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hr ⊢
  rw [center_rows37] at h
  exact hr.trans h

/-- The checked prime-power prefix gives the degree-3 moment lower endpoint. -/
private theorem moment3 :
    (861782 / 100000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 37, quarterMangoldtMoment 3 n := by
  have h :=
    quarter_moment_prefix_lower (by decide : 37 ≤ 50000) endpoints 3
      (center_rows37.symm ▸ quarter_moment_lower_check_sound endpoints_checked)
  have hn :
    (861782 / 100000 : ℚ) ≤
      (List.zipWith (fun r u ↦ r.lo * (((r.k + 1 : ℕ) : ℚ) * r.lo) ^ 3 * u) (centerRows0.take 19)
          endpoints).sum := by
    decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hn
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hr ⊢
  rw [center_rows37] at h
  exact hr.trans h

/-- The checked prime-power prefix gives the degree-4 moment lower endpoint. -/
private theorem moment4 :
    (2306194 / 100000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 37, quarterMangoldtMoment 4 n := by
  have h :=
    quarter_moment_prefix_lower (by decide : 37 ≤ 50000) endpoints 4
      (center_rows37.symm ▸ quarter_moment_lower_check_sound endpoints_checked)
  have hn :
    (2306194 / 100000 : ℚ) ≤
      (List.zipWith (fun r u ↦ r.lo * (((r.k + 1 : ℕ) : ℚ) * r.lo) ^ 4 * u) (centerRows0.take 19)
          endpoints).sum := by
    decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hn
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hr ⊢
  rw [center_rows37] at h
  exact hr.trans h

/-- The checked prime-power prefix gives the degree-5 moment lower endpoint. -/
private theorem moment5 :
    (6580623 / 100000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 37, quarterMangoldtMoment 5 n := by
  have h :=
    quarter_moment_prefix_lower (by decide : 37 ≤ 50000) endpoints 5
      (center_rows37.symm ▸ quarter_moment_lower_check_sound endpoints_checked)
  have hn :
    (6580623 / 100000 : ℚ) ≤
      (List.zipWith (fun r u ↦ r.lo * (((r.k + 1 : ℕ) : ℚ) * r.lo) ^ 5 * u) (centerRows0.take 19)
          endpoints).sum := by
    decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hn
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hr ⊢
  rw [center_rows37] at h
  exact hr.trans h

/-- A rational logarithm certificate bounds the exponential scale from below. -/
private theorem exp_lower : (29359 / 500000 : ℝ) ≤ Real.exp (-((27 / 25 : ℝ) * (21 / 8))) := by
  have h :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck (500000 / 29359) 5 24 (567 / 200) 3 = true by
          decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  have hx := Real.exp_le_exp.mpr (neg_le_neg h)
  rw [Real.exp_neg (Real.log (500000 / 29359)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 500000 / 29359)] at hx
  norm_num only at hx ⊢
  exact hx

/-- The certified inverse power and exponential bound give a common lower scale. -/
private theorem scale_lower :
    (27 / 25 : ℝ) ^ 5 / 120 * (29359 / 500000) * (18611 / 1000000) ≤
      (27 / 25 : ℝ) ^ 5 / 120 * Real.exp (-((27 / 25 : ℝ) * (21 / 8))) *
        (40 : ℝ) ^ (-(27 / 25 : ℝ)) := by
  have h :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 40 (18611 / 1000000) 1 27 25 =
            true
          by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at h
  exact
    mul_le_mul (mul_le_mul_of_nonneg_left exp_lower (by norm_num only)) h (by norm_num only)
      (by positivity)

/-- Combine the six moment lower bounds at the rational coordinate lower endpoint. -/
private theorem prefix_polynomial_lower :
    1 * (6313879 / 1000000 : ℝ) ^ 5 * (103198 / 100000) +
        5 * (6313879 / 1000000 : ℝ) ^ 4 * (171305 / 100000) +
        10 * (6313879 / 1000000 : ℝ) ^ 3 * (355596 / 100000) +
        10 * (6313879 / 1000000 : ℝ) ^ 2 * (861782 / 100000) +
        5 * (6313879 / 1000000 : ℝ) ^ 1 * (2306194 / 100000) +
        1 * (6313879 / 1000000 : ℝ) ^ 0 * (6580623 / 100000) ≤
      ∑ j ∈ Finset.range 6,
        ((Nat.choose 5 j : ℕ) : ℝ) * ((21 / 8 : ℝ) + Real.log 40) ^ (5 - j) *
          ∑ n ∈ Finset.Ioc 0 37, quarterMangoldtMoment j n := by
  have hz := uniform40_coord_bounds.1
  have hz0 : (0 : ℝ) ≤ 6313879 / 1000000 := by norm_num only
  have hz' := hz0.trans hz
  have h0 := mul_le_mul (pow_le_pow_left₀ hz0 hz 5) moment0 (by norm_num only) (pow_nonneg hz' _)
  have h1 := mul_le_mul (pow_le_pow_left₀ hz0 hz 4) moment1 (by norm_num only) (pow_nonneg hz' _)
  have h2 := mul_le_mul (pow_le_pow_left₀ hz0 hz 3) moment2 (by norm_num only) (pow_nonneg hz' _)
  have h3 := mul_le_mul (pow_le_pow_left₀ hz0 hz 2) moment3 (by norm_num only) (pow_nonneg hz' _)
  have h4 := mul_le_mul (pow_le_pow_left₀ hz0 hz 1) moment4 (by norm_num only) (pow_nonneg hz' _)
  have h5 := mul_le_mul (pow_le_pow_left₀ hz0 hz 0) moment5 (by norm_num only) (pow_nonneg hz' _)
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose, Nat.reduceSub,
    Nat.reduceAdd, Nat.cast_ofNat, pow_zero, pow_one, mul_one, add_zero,
    zero_add] at h0 h1 h2 h3 h4 h5 ⊢
  linarith only [h0, h1, h2, h3, h4, h5]

/-- The reflected finite sum up to 37 is at least 0.497 at cutoff 40. -/
public theorem uniform_reflected_lower40 :
    (497 / 1000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 37, refinedDualWeight 40 n := by
  rw [quarter_reflected_finite_moments (by norm_num only : (1 : ℝ) ≤ 40)]
  have h := mul_le_mul scale_lower prefix_polynomial_lower (by norm_num only) (by positivity)
  exact le_trans (by norm_num only) h

/-- The polynomial of the certified lower moments through 37. -/
private noncomputable def prefix37Polynomial (z : ℝ) : ℝ :=
  1 * z ^ 5 * (103198 / 100000) + 5 * z ^ 4 * (171305 / 100000) + 10 * z ^ 3 * (355596 / 100000) +
    10 * z ^ 2 * (861782 / 100000) +
    5 * z ^ 1 * (2306194 / 100000) +
    1 * z ^ 0 * (6580623 / 100000)

/-- The polynomial evaluated at a nonnegative lower coordinate bounds the
actual finite binomial expression through 31. -/
private theorem prefix37_polynomial_lower {z Z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ Z) :
    prefix37Polynomial z ≤
      ∑ j ∈ Finset.range 6,
        ((Nat.choose 5 j : ℕ) : ℝ) * Z ^ (5 - j) *
          ∑ n ∈ Finset.Ioc 0 37, quarterMangoldtMoment j n := by
  have hz' := hz0.trans hz
  have h0 := mul_le_mul (pow_le_pow_left₀ hz0 hz 5) moment0 (by norm_num only) (pow_nonneg hz' _)
  have h1 := mul_le_mul (pow_le_pow_left₀ hz0 hz 4) moment1 (by norm_num only) (pow_nonneg hz' _)
  have h2 := mul_le_mul (pow_le_pow_left₀ hz0 hz 3) moment2 (by norm_num only) (pow_nonneg hz' _)
  have h3 := mul_le_mul (pow_le_pow_left₀ hz0 hz 2) moment3 (by norm_num only) (pow_nonneg hz' _)
  have h4 := mul_le_mul (pow_le_pow_left₀ hz0 hz 1) moment4 (by norm_num only) (pow_nonneg hz' _)
  have h5 := mul_le_mul (pow_le_pow_left₀ hz0 hz 0) moment5 (by norm_num only) (pow_nonneg hz' _)
  norm_num only [prefix37Polynomial, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose,
    Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat, pow_zero, pow_one, mul_one, add_zero,
    zero_add] at h0 h1 h2 h3 h4 h5 ⊢
  linarith only [h0, h1, h2, h3, h4, h5]

/-- Transfer a certified inverse power and coordinate lower bound to the
cutoff-37 reflected finite sum at any scale at least one. -/
private theorem reflected37_lower_of_bounds {x W Z D : ℝ} (hx : 1 ≤ x) (hW : 0 ≤ W) (hZ : 0 ≤ Z)
    (hw : W ≤ x ^ (-(27 / 25 : ℝ))) (hz : Z ≤ (21 / 8 : ℝ) + Real.log x)
    (hD : D ≤ (27 / 25 : ℝ) ^ 5 / 120 * (29359 / 500000) * W * prefix37Polynomial Z) :
    D ≤ ∑ n ∈ Finset.Ioc 0 37, refinedDualWeight x n := by
  have ha : (0 : ℝ) ≤ (27 / 25 : ℝ) ^ 5 / 120 := by norm_num only
  have he := mul_le_mul_of_nonneg_left exp_lower ha
  have hs := mul_le_mul he hw hW (mul_nonneg ha (Real.exp_pos _).le)
  have hP : 0 ≤ prefix37Polynomial Z := by
    dsimp only [prefix37Polynomial]
    positivity
  rw [quarter_reflected_finite_moments hx]
  exact hD.trans (mul_le_mul hs (prefix37_polynomial_lower hZ hz) hP (by positivity))

/-- The cutoff-37 moment prefix gives the reflected lower input at scale 136. -/
public theorem uniform_reflected_lower136 :
    (2634 / 10000 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 37, refinedDualWeight 136 n := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 136 7 48 (4912654 / 1000000) 6 = true by
          decide +kernel)).1
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 136 (49633851 / 10000000000) 1
              27 25 =
            true
          by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    reflected37_lower_of_bounds (by norm_num only) (by norm_num only) (by norm_num only) hp
      (show (7537654 / 1000000 : ℝ) ≤ (21 / 8 : ℝ) + Real.log 136 by linarith only [hl])
      (by norm_num only [prefix37Polynomial])

end PseudoPrime.PrimeTestBounds.MillerRabin
