/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.StaircaseCorrelation
public import PseudoPrime.PrimeTestBounds.MillerRabin.Finite027Staircase
import all PseudoPrime.PrimeTestBounds.MillerRabin.Finite027Staircase
import PseudoPrime.Analysis.ExponentialTaylorCertificates
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Large-lag correlation bounds for the coefficient 0.27 staircase -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private noncomputable def rawStairHeight (i : ℕ) : ℝ :=
  finite027StairSample i

private noncomputable def rawStairLag (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (36160 - k), rawStairHeight i * rawStairHeight (i + k)

private noncomputable def rawStairSquare : ℝ :=
  ∑ i ∈ Finset.range 36160, rawStairHeight i ^ 2

/-- The unnormalized autocorrelation on the original grid, obtained
by restoring the square mass and the original units of the samples. -/
public noncomputable def finite027StairCorrelation (y : ℝ) : ℝ :=
  gridCorrelation 36160 (1 / 1280) rawStairHeight y * rawStairSquare / (1280 * 10 ^ 30)

private theorem raw_stair_square_pos : 0 < rawStairSquare := by
  have h : finite027StairSample 0 = 367000000 := by decide +kernel
  have hlead : 0 < rawStairHeight 0 ^ 2 := by
    unfold rawStairHeight
    rw [h]
    norm_num only
  unfold rawStairSquare
  exact
    hlead.trans_le
      (Finset.single_le_sum (s := Finset.range 36160) (f := fun i ↦ rawStairHeight i ^ 2)
        (fun i _ ↦ sq_nonneg (rawStairHeight i)) (Finset.mem_range.mpr (by decide : 0 < 36160)))

/-- The correlation equals the translated-staircase integral in the
original sample units. Each raw height represents 10^-15. -/
public theorem finite027_stair_correlation_integral (y : ℝ) :
    finite027StairCorrelation y =
      (∫ x : ℝ,
          gridStaircase 36160 (1 / 1280) (fun i ↦ finite027StairSample i) (-x) *
            gridStaircase 36160 (1 / 1280) (fun i ↦ finite027StairSample i) (y - x)) /
        (10 : ℝ) ^ 30 := by
  unfold finite027StairCorrelation
  rw [grid_correlation_eq_integral (by norm_num only), ← rawStairSquare,
    div_mul_eq_div_div _ (1 / 1280 : ℝ) rawStairSquare, div_mul_cancel₀ _ raw_stair_square_pos.ne',
    div_div]
  rw [show (1 / 1280 : ℝ) * (1280 * 10 ^ 30) = 10 ^ 30 by ring]
  unfold rawStairHeight
  rfl

private theorem staircase_tail_ratio_upper :
    Real.exp (-(1 / 2560 : ℝ)) ≤ 5119 / 5121 + 1 / (200000000000 : ℝ) := by
  have h := Analysis.gamma_exp_taylor_upper_valid (t := (1 / 2560 : ℚ)) (by norm_num only)
  have hq : Analysis.gammaExpTaylorUpper (1 / 2560) ≤ (5119 / 5121 + 1 / 200000000000 : ℚ) := by
    decide +kernel
  have h' := h.trans ((Rat.cast_le (K := ℝ)).mpr hq)
  simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h'

private theorem staircase_tail_step_lower (k : ℕ) :
    (5119 * (staircaseTail k : ℝ) - 2560) / 5121 ≤ (staircaseTail (k + 1) : ℝ) := by
  let a := 5119 * staircaseTail k + 2560
  have h :
    (5121 : ℝ) * (staircaseTail (k + 1) : ℝ) + (a % 5121 : ℕ) =
      5119 * (staircaseTail k : ℝ) + 2560 := by
    rw [staircaseTail]
    exact_mod_cast Nat.div_add_mod a 5121
  have hm : ((a % 5121 : ℕ) : ℝ) ≤ 5120 := by
    exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt a (by decide : 0 < 5121))
  exact (div_le_iff₀ (by norm_num only)).mpr (by linarith only [h, hm])

private theorem staircase_tail_lower (k : ℕ) :
    304665448000000 * Real.exp (-(k : ℝ) / 2560) - 4000000 ≤ (staircaseTail k : ℝ) := by
  induction k with
  | zero =>
    simp only [staircaseTail, Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, mul_one,
      Nat.cast_ofNat]
    norm_num only
  | succ k ih =>
    have ht := staircase_tail_step_lower k
    have hE : Real.exp (-(k : ℝ) / 2560) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) (by norm_num only))
    have hscale :=
      mul_le_mul_of_nonneg_right staircase_tail_ratio_upper
        (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 304665448000000)
          (Real.exp_pos (-(k : ℝ) / 2560)).le)
    rw [Nat.cast_succ, neg_add_rev, add_div, Real.exp_add]
    nlinarith only [ht, ih, hE, hscale]

/-- The rounded tail stays within 4,000,000 integer sample units of the
matching exponential. This two-sided estimate permits signed weights. -/
public theorem finite027_stair_tail_error {i : ℕ} (hi : 8320 ≤ i) :
    |(finite027StairSample i : ℝ) - 304665448000000 * Real.exp (-((i - 8320 : ℕ) : ℝ) / 2560)| ≤
      4000000 := by
  have hu := (finite027_stair_tail_bound hi).2
  have hl := staircase_tail_lower (i - 8320)
  have he : (finite027StairSample i : ℝ) = (staircaseTail (i - 8320) : ℝ) := by
    rw [finite027StairSample, ite_eq_right (not_lt_of_ge hi), Int.cast_natCast]
  rw [← he] at hl
  exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩

private theorem staircase_tail_constant :
    304665448000000 * Real.exp (8321 / 2560 : ℝ) ≤ 7.87 * (10 : ℝ) ^ 15 := by
  let t : ℚ := 8321 / 2560
  let E := Analysis.gammaExpTaylorLower t 24
  have hE : 0 < E := by decide +kernel
  have h :=
    Analysis.gamma_exp_taylor_lower_valid (t := t) (n := 24) (by norm_num only [t])
      (by norm_num only [t])
  rw [Real.exp_neg] at h
  have h' :=
    (inv_le_inv₀ (inv_pos.mpr (Real.exp_pos (t : ℝ))) ((Rat.cast_pos (K := ℝ)).mpr hE)).mpr h
  rw [inv_inv] at h'
  have hq : (304665448000000 : ℚ) * E⁻¹ ≤ (787 / 100 : ℚ) * 10 ^ 15 := by decide +kernel
  have hc := (Rat.cast_le (K := ℝ)).mpr hq
  simp only [Rat.cast_mul, Rat.cast_inv, Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow] at hc
  have ht : (t : ℝ) = 8321 / 2560 := by norm_num only [t, Rat.cast_div, Rat.cast_ofNat]
  rw [ht] at h'
  rw [show (787 / 100 : ℝ) = 7.87 by norm_num only] at hc
  exact (mul_le_mul_of_nonneg_left h' (by norm_num only)).trans hc

/-- The lower normalization constant for the signed exponential prefix. -/
public theorem finite027_lag_scale_lower :
    (7.856 : ℝ) * 10 ^ 15 ≤ 304665448000000 * Real.exp (8320 / 2560 : ℝ) := by
  let E := Analysis.gammaExpTaylorUpper (13 / 4)
  have hE : 0 < E := by decide +kernel
  have he := Analysis.gamma_exp_taylor_upper_valid (t := (13 / 4 : ℚ)) (by norm_num only)
  rw [Real.exp_neg] at he
  have hl :=
    (inv_le_inv₀ ((Rat.cast_pos (K := ℝ)).mpr hE) (inv_pos.mpr (Real.exp_pos (↑(13 / 4 : ℚ))))).mpr
      he
  rw [inv_inv] at hl
  have hq : (7856 / 1000 : ℚ) * 10 ^ 15 ≤ 304665448000000 * E⁻¹ := by decide +kernel
  have h := (Rat.cast_le (K := ℝ)).mpr hq
  norm_num only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_inv] at h hl
  norm_num only
  exact h.trans (mul_le_mul_of_nonneg_left hl (by norm_num only))

private theorem staircase_exp_nat_le (n : ℕ) : Real.exp (n : ℝ) ≤ (3 : ℝ) ^ n := by
  have h := Real.exp_nsmul (1 : ℝ) n
  simp only [nsmul_eq_mul, mul_one] at h
  rw [h]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num only)) _

private theorem staircase_term_bound {i k : ℕ} {y : ℝ} (hi : i < 6720) (hk : 8320 ≤ k)
    (hy : y ≤ 28.25) (hy' : y ≤ ((k : ℝ) + 1) / 1280) :
    Real.exp (y / 2) * (rawStairHeight i * rawStairHeight (i + k)) ≤
      7.871 * (10 : ℝ) ^ 15 * staircaseWeighted i := by
  have hip : i < 8320 := hi.trans (by decide)
  have hik : 8320 ≤ i + k := hk.trans (Nat.le_add_left _ _)
  have htail := finite027_stair_tail_bound hik
  have hnonneg : 0 ≤ rawStairHeight (i + k) := by
    unfold rawStairHeight
    exact_mod_cast htail.1
  have hpos : rawStairHeight i ≤ ((staircaseCubic i).toNat : ℝ) := by
    unfold rawStairHeight
    rw [finite027StairSample, ite_eq_left hip]
    rcases le_total 0 (staircaseCubic i) with h | h
    · exact_mod_cast (Int.toNat_of_nonneg h).symm.le
    · exact (Int.cast_nonpos.mpr h).trans (Nat.cast_nonneg _)
  have hx :
    Real.exp (y / 2) * Real.exp (-((i + k - 8320 : ℕ) : ℝ) / 2560) ≤
      Real.exp (8321 / 2560 : ℝ) * Real.exp (-(i : ℝ) / 2560) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simp only [Nat.cast_sub hik, Nat.cast_add, Nat.cast_ofNat]
    linarith only [hy']
  have hmain :
    304665448000000 * (Real.exp (y / 2) * Real.exp (-((i + k - 8320 : ℕ) : ℝ) / 2560)) ≤
      (7.87 * (10 : ℝ) ^ 15) * Real.exp (-(i : ℝ) / 2560) := by
    refine (mul_le_mul_of_nonneg_left hx (by norm_num only)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right staircase_tail_constant (Real.exp_pos _).le
  have hEy : Real.exp (y / 2) ≤ (3 : ℝ) ^ 15 :=
    (Real.exp_le_exp.mpr (by linarith only [hy] : y / 2 ≤ (15 : ℕ))).trans (staircase_exp_nat_le 15)
  have hiR : (i : ℝ) ≤ 6720 := by exact_mod_cast hi.le
  have hEi : Real.exp ((i : ℝ) / 2560) ≤ 27 := by
    have h :=
      (Real.exp_le_exp.mpr (by linarith only [hiR] : (i : ℝ) / 2560 ≤ (3 : ℕ))).trans
        (staircase_exp_nat_le 3)
    norm_num only [Nat.cast_ofNat] at h
    exact h
  have hround : 1281 * Real.exp (y / 2) ≤ (0.001 * (10 : ℝ) ^ 15) * Real.exp (-(i : ℝ) / 2560) := by
    rw [show -(i : ℝ) / 2560 = -((i : ℝ) / 2560) from neg_div _ _, Real.exp_neg, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    have h := mul_le_mul hEy hEi (Real.exp_pos _).le (by norm_num only : (0 : ℝ) ≤ 3 ^ 15)
    nlinarith only [h]
  have htotal := mul_le_mul_of_nonneg_left htail.2 (Real.exp_pos (y / 2)).le
  have hscaled :
    Real.exp (y / 2) * rawStairHeight (i + k) ≤
      (7.871 * (10 : ℝ) ^ 15) * Real.exp (-(i : ℝ) / 2560) := by
    change Real.exp (y / 2) * (finite027StairSample (i + k) : ℝ) ≤ _
    nlinarith only [htotal, hmain, hround]
  unfold staircaseWeighted
  rw [← mul_assoc, mul_comm (Real.exp (y / 2)) (rawStairHeight i), mul_assoc,
    mul_left_comm (7.871 * (10 : ℝ) ^ 15)]
  exact mul_le_mul hpos hscaled (mul_nonneg (Real.exp_pos _).le hnonneg) (Nat.cast_nonneg _)

private theorem staircase_lag_bound {m k : ℕ} {y B : ℝ} (hm : m ≤ 6720) (hk : 8320 ≤ k)
    (hwidth : 36160 - k ≤ m) (hy : y ≤ 28.25) (hy' : y ≤ ((k : ℝ) + 1) / 1280)
    (hB : finite027StairPosMass m ≤ B) :
    Real.exp (y / 2) * rawStairLag k ≤ 7.871 * (1280 * (10 : ℝ) ^ 30) * B := by
  unfold rawStairLag
  have hs :=
    Finset.sum_le_sum (s := Finset.range (36160 - k)) fun i hi ↦
      staircase_term_bound ((Finset.mem_range.mp hi).trans_le (hwidth.trans hm)) hk hy hy'
  simp only [← Finset.mul_sum] at hs
  have hsum :
    (∑ i ∈ Finset.range (36160 - k), staircaseWeighted i) ≤
      ∑ i ∈ Finset.range m, staircaseWeighted i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hwidth)
      (fun i _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
  unfold finite027StairPosMass at hB
  have hh := hsum.trans ((div_le_iff₀ (by norm_num only)).mp hB)
  refine hs.trans ((mul_le_mul_of_nonneg_left hh (by norm_num only)).trans_eq ?_)
  ring

private theorem staircase_corr_interpolate {k : ℕ} {t : ℝ} (hk : k < 36160) (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) :
    finite027StairCorrelation ((1 / 1280 : ℝ) * ((k : ℝ) + t)) =
      ((1 - t) * rawStairLag k + t * rawStairLag (k + 1)) / (1280 * 10 ^ 30) := by
  unfold finite027StairCorrelation
  rw [grid_correlation_interpolate (by norm_num only) hk ht₀ ht₁ rawStairHeight]
  exact congrArg (· / (1280 * 10 ^ 30)) (div_mul_cancel₀ _ raw_stair_square_pos.ne')

private theorem staircase_lag_term_error {i k : ℕ} (hk : 8320 ≤ k) :
    |Real.exp ((k : ℝ) / 2560) * (rawStairHeight i * rawStairHeight (i + k)) -
          (304665448000000 * Real.exp (8320 / 2560 : ℝ)) *
            (rawStairHeight i * Real.exp (-(i : ℝ) / 2560))| ≤
      (4000000 * Real.exp ((k : ℝ) / 2560)) * |rawStairHeight i| := by
  have hik : 8320 ≤ i + k := hk.trans (Nat.le_add_left _ _)
  have h := finite027_stair_tail_error hik
  have he :
    Real.exp ((k : ℝ) / 2560) * Real.exp (-((i + k - 8320 : ℕ) : ℝ) / 2560) =
      Real.exp (8320 / 2560 : ℝ) * Real.exp (-(i : ℝ) / 2560) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [Nat.cast_sub hik, Nat.cast_add, Nat.cast_ofNat]
    ring
  calc
    _ =
        |Real.exp ((k : ℝ) / 2560) * rawStairHeight i *
            (rawStairHeight (i + k) -
              304665448000000 * Real.exp (-((i + k - 8320 : ℕ) : ℝ) / 2560))| :=
      by
      congr 1
      linear_combination (304665448000000 * rawStairHeight i) * he
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact
        (mul_le_mul_of_nonneg_left h (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))).trans_eq
          (by ring)

/-- At integer lags within the exponential tail, the weighted correlation is
approximated by a signed exponential prefix. Its error uses the absolute
prefix mass and the uniform bound for the rounded second factor. -/
public theorem finite027_stair_lag_error {k : ℕ} (hk : 8320 ≤ k) (hcap : k < 36160) :
    |Real.exp ((k : ℝ) / 2560) * finite027StairCorrelation ((k : ℝ) / 1280) -
          ((304665448000000 * Real.exp (8320 / 2560 : ℝ)) *
              ∑ i ∈ Finset.range (36160 - k),
                (finite027StairSample i : ℝ) * Real.exp (-(i : ℝ) / 2560)) /
            (1280 * 10 ^ 30)| ≤
      ((4000000 * Real.exp ((k : ℝ) / 2560)) *
          ∑ i ∈ Finset.range (36160 - k), |(finite027StairSample i : ℝ)|) /
        (1280 * 10 ^ 30) := by
  have hgrid := staircase_corr_interpolate (t := 0) hcap le_rfl zero_le_one
  simp only [add_zero, sub_zero, one_mul, zero_mul] at hgrid
  rw [show (1 / 1280 : ℝ) * (k : ℝ) = (k : ℝ) / 1280 by ring] at hgrid
  have hden : 0 < (1280 : ℝ) * 10 ^ 30 := by norm_num only
  rw [hgrid, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hden]
  apply div_le_div_of_nonneg_right _ (by norm_num only)
  change
    |Real.exp ((k : ℝ) / 2560) * rawStairLag k -
          (304665448000000 * Real.exp (8320 / 2560 : ℝ)) *
            ∑ i ∈ Finset.range (36160 - k), rawStairHeight i * Real.exp (-(i : ℝ) / 2560)| ≤
      (4000000 * Real.exp ((k : ℝ) / 2560)) * ∑ i ∈ Finset.range (36160 - k), |rawStairHeight i|
  unfold rawStairLag
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ staircase_lag_term_error hk)

private theorem staircase_exp_mix_lower {x t B u v : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hB : 0 ≤ B)
    (hu : B ≤ Real.exp (x / 2560) * u) (hv : B ≤ Real.exp ((x + 1) / 2560) * v) :
    B ≤ Real.exp ((x + t) / 2560) * ((1 - t) * u + t * v) := by
  let l := Real.exp (t / 2560)
  let r := Real.exp ((t - 1) / 2560)
  have hl : 0 ≤ (1 - t) * l := mul_nonneg (sub_nonneg.mpr ht₁) (Real.exp_pos _).le
  have hr : 0 ≤ t * r := mul_nonneg ht₀ (Real.exp_pos _).le
  have hsum : 1 ≤ (1 - t) * l + t * r := by
    have h₀ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t / 2560)) (sub_nonneg.mpr ht₁)
    have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((t - 1) / 2560)) ht₀
    change _ ≤ (1 - t) * Real.exp (t / 2560) + t * Real.exp ((t - 1) / 2560)
    linarith only [add_le_add h₀ h₁,
      show (1 - t) * (t / 2560 + 1) + t * ((t - 1) / 2560 + 1) = 1 by ring]
  have hleft : l * Real.exp (x / 2560) = Real.exp ((x + t) / 2560) := by
    unfold l
    rw [← Real.exp_add]
    congr 1
    ring
  have hright : r * Real.exp ((x + 1) / 2560) = Real.exp ((x + t) / 2560) := by
    unfold r
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    B ≤ B * ((1 - t) * l + t * r) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsum hB
    _ = ((1 - t) * l) * B + (t * r) * B := by ring
    _ ≤ ((1 - t) * l) * (Real.exp (x / 2560) * u) + (t * r) * (Real.exp ((x + 1) / 2560) * v) :=
      add_le_add (mul_le_mul_of_nonneg_left hu hl) (mul_le_mul_of_nonneg_left hv hr)
    _ = (l * Real.exp (x / 2560)) * ((1 - t) * u) + (r * Real.exp ((x + 1) / 2560)) * (t * v) := by
      ring
    _ = _ := by rw [hleft, hright, ← mul_add]

/-- A nonnegative common lower bound at two adjacent grid lags also
bounds the weighted correlation throughout their closed cell. Convexity
of the exponential compensates for the linear interpolation. -/
public theorem finite027_weighted_corr_cell_lower {k : ℕ} {t B : ℝ} (hk : k < 36160) (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) (hB : 0 ≤ B)
    (h₀ : B ≤ Real.exp ((k : ℝ) / 2560) * finite027StairCorrelation ((k : ℝ) / 1280))
    (h₁ : B ≤ Real.exp (((k : ℝ) + 1) / 2560) * finite027StairCorrelation (((k : ℝ) + 1) / 1280)) :
    B ≤
      Real.exp (((k : ℝ) + t) / 2560) *
        finite027StairCorrelation ((1 / 1280 : ℝ) * ((k : ℝ) + t)) := by
  have hleft := staircase_corr_interpolate (t := 0) hk le_rfl zero_le_one
  have hright := staircase_corr_interpolate (t := 1) hk zero_le_one le_rfl
  simp only [add_zero, sub_zero, one_mul, zero_mul, sub_self, zero_add] at hleft hright
  rw [show (1 / 1280 : ℝ) * k = k / 1280 by ring] at hleft
  rw [show (1 / 1280 : ℝ) * ((k : ℝ) + 1) = ((k : ℝ) + 1) / 1280 by ring] at hright
  rw [hleft] at h₀
  rw [hright] at h₁
  rw [staircase_corr_interpolate hk ht₀ ht₁]
  rw [show
      ((1 - t) * rawStairLag k + t * rawStairLag (k + 1)) / (1280 * 10 ^ 30) =
        (1 - t) * (rawStairLag k / (1280 * 10 ^ 30)) + t * (rawStairLag (k + 1) / (1280 * 10 ^ 30))
      by ring]
  exact staircase_exp_mix_lower ht₀ ht₁ hB h₀ h₁

private theorem staircase_weighted_corr_bound {a m : ℕ} {y B : ℝ} (ha : 23 ≤ a) (hm : m ≤ 6720)
    (hwidth : 36160 - 1280 * a ≤ m) (hy : (a : ℝ) ≤ y) (hy' : y ≤ 28.25) (hB₀ : 0 ≤ B)
    (hB : finite027StairPosMass m ≤ B) :
    Real.exp (y / 2) * finite027StairCorrelation y ≤ 7.871 * B := by
  have hy₀ := (Nat.cast_nonneg (α := ℝ) a).trans hy
  let k := ⌊1280 * y⌋₊
  have hx : 0 ≤ 1280 * y := mul_nonneg (by norm_num only) hy₀
  have hfloor : (k : ℝ) ≤ 1280 * y := Nat.floor_le hx
  by_cases hk : k < 36160
  · let t := 1280 * y - (k : ℝ)
    have hright : 1280 * y ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have ht₀ : 0 ≤ t := sub_nonneg.mpr hfloor
    have ht₁ : t ≤ 1 := by
      dsimp only [t]
      linarith only [hright]
    have hka : 1280 * a ≤ k := by
      apply (Nat.le_floor_iff hx).mpr
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left hy (by norm_num only)
    have hkl : 8320 ≤ k :=
      (by decide : 8320 ≤ 1280 * 23).trans ((Nat.mul_le_mul_left _ ha).trans hka)
    have hw := (Nat.sub_le_sub_left hka 36160).trans hwidth
    have hyk : y ≤ ((k : ℝ) + 1) / 1280 := by linarith only [hright]
    have hyk' : y ≤ (((k + 1 : ℕ) : ℝ) + 1) / 1280 := by
      simp only [Nat.cast_succ]
      linarith only [hyk]
    have h1 := staircase_lag_bound hm hkl hw hy' hyk hB
    have h2 :=
      staircase_lag_bound hm (hkl.trans (Nat.le_succ k))
        ((Nat.sub_le_sub_left (Nat.le_succ k) _).trans hw) hy' hyk' hB
    have hf :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht₁))
        (mul_le_mul_of_nonneg_left h2 ht₀)
    have he : y = (1 / 1280 : ℝ) * ((k : ℝ) + t) := by
      dsimp only [t]
      ring
    rw [he, staircase_corr_interpolate hk ht₀ ht₁, ← he, ← mul_div_assoc]
    exact (div_le_iff₀ (by norm_num only)).mpr (by nlinarith only [hf])
  have hrad : (36160 : ℝ) * (1 / 1280) ≤ |y| := by
    have hk' : (36160 : ℝ) ≤ k := by exact_mod_cast le_of_not_gt hk
    rw [abs_of_nonneg hy₀]
    linarith only [hk', hfloor]
  unfold finite027StairCorrelation
  rw [grid_correlation_zero (by norm_num only) rawStairHeight hrad, zero_mul, zero_div, mul_zero]
  exact mul_nonneg (by norm_num only) hB₀

/-- The four pointwise envelopes of the weighted correlation above log
23. The tail bound and four positive cubic prefixes suffice; no table
of correlation coefficients is needed. -/
public theorem finite027_weighted_correlation_caps :
    (∀ y ∈ Set.Icc (23 : ℝ) 24, Real.exp (y / 2) * finite027StairCorrelation y ≤ 2.8) ∧
      (∀ y ∈ Set.Icc (24 : ℝ) 25, Real.exp (y / 2) * finite027StairCorrelation y ≤ 2.25) ∧
      (∀ y ∈ Set.Icc (25 : ℝ) 26, Real.exp (y / 2) * finite027StairCorrelation y ≤ 1.06) ∧
      (∀ y ∈ Set.Icc (26 : ℝ) 28.25, Real.exp (y / 2) * finite027StairCorrelation y ≤ 0.04) := by
  obtain ⟨h1, h2, h3, h4⟩ := finite027_stair_positive_masses
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    have h :=
      staircase_weighted_corr_bound (a := 23) (by decide) (by decide) (by decide) hy.1
        (hy.2.trans (by norm_num only)) (by norm_num only) h1
    exact h.trans (by norm_num only)
  · intro y hy
    have h :=
      staircase_weighted_corr_bound (a := 24) (by decide) (by decide) (by decide) hy.1
        (hy.2.trans (by norm_num only)) (by norm_num only) h2
    exact h.trans (by norm_num only)
  · intro y hy
    have h :=
      staircase_weighted_corr_bound (a := 25) (by decide) (by decide) (by decide) hy.1
        (hy.2.trans (by norm_num only)) (by norm_num only) h3
    exact h.trans (by norm_num only)
  · intro y hy
    have h :=
      staircase_weighted_corr_bound (a := 26) (by decide) (by decide) (by decide) hy.1 hy.2
        (by norm_num only) h4
    exact h.trans (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
