/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.Finite027Correlation
public import PseudoPrime.PrimeTestBounds.MillerRabin.StaircaseCorrApprox
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import PseudoPrime.Analysis.ExponentialTaylorCertificates
import PseudoPrime.Analysis.LogTaylorBounds
import Mathlib.Data.Nat.Sqrt

/-! # Block averages for the small-lag coefficient 0.27 correlation -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The mean of eight consecutive raw integer heights of the original
staircase, for use on the coarser grid of spacing 1/160. -/
public noncomputable def finite027HeightMean (j : ℕ) : ℝ :=
  (∑ i ∈ Finset.range 8, (finite027StairSample (8 * j + i) : ℝ)) / 8

/-- The unnormalized autocorrelation of the block means, restored
to the original height scale. The 4520 cells have the same support
as the 36160 cells of the original staircase. -/
public noncomputable def finite027CoarseCorrelation (x : ℝ) : ℝ :=
  gridRawCorrelation 4520 (1 / 160) finite027HeightMean x / 10 ^ 30

private theorem finite027_mean_error_zero (m : ℕ) :
    ∑ i ∈ Finset.range (8 * m), ((finite027StairSample i : ℝ) - finite027HeightMean (i / 8)) =
      0 := by
  induction m with
  | zero => simp only [Nat.mul_zero, Finset.sum_range_zero]
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
    calc
      _ = ∑ i ∈ Finset.range 8, ((finite027StairSample (8 * m + i) : ℝ) - finite027HeightMean m) :=
        by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Nat.mul_add_div (by decide : 0 < 8), Nat.div_eq_of_lt (Finset.mem_range.mp hi),
          Nat.add_zero]
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        unfold finite027HeightMean
        norm_num only [Nat.cast_ofNat]
        ring

/-- A cumulative raw error at most 6*10^12, variation at most 2.1*10^15,
and squared raw error at most 4*10^27 suffice for a uniform correlation
error of 0.000023 on the small-lag range. -/
public theorem finite027_coarse_corr_error {x : ℝ} (hx₀ : 0 ≤ x) (hx₈ : x ≤ 8)
    (hPrefix :
      ∀ i ≤ 36160,
        |∑ j ∈ Finset.range i, ((finite027StairSample j : ℝ) - finite027HeightMean (j / 8))| ≤
          6 * 10 ^ 12)
    (hVariation : gridVariation 36160 (fun i ↦ finite027HeightMean (i / 8)) ≤ 2.1 * 10 ^ 15)
    (hSquare :
      ∑ i ∈ Finset.range 36160, ((finite027StairSample i : ℝ) - finite027HeightMean (i / 8)) ^ 2 ≤
        4 * 10 ^ 27) :
    |finite027StairCorrelation x - finite027CoarseCorrelation x| ≤ 0.000023 := by
  have hh : (0 : ℝ) < 1 / 1280 := by norm_num only
  have hx : x < ((4520 * 8 : ℕ) : ℝ) * (1 / 1280) := hx₈.trans_lt (by norm_num only)
  have h :=
    grid_raw_corr_sub_le (N := 4520 * 8) (f := fun i ↦ finite027StairSample i) (g := fun i ↦
      finite027HeightMean (i / 8)) hh hx₀ hx (by norm_num only) hPrefix
      (by simpa only [Nat.mul_comm 4520 8] using finite027_mean_error_zero 4520)
  rw [grid_raw_corr_refine (by decide : 0 < 8) hh finite027HeightMean,
    show (1 / 1280 : ℝ) * (8 : ℕ) = 1 / 160 by norm_num only] at h
  rw [finite027_stair_correlation_integral, finite027CoarseCorrelation, ← sub_div, abs_div,
    abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 10 ^ 30)]
  apply (div_le_iff₀ (by norm_num only : (0 : ℝ) < 10 ^ 30)).mpr
  refine h.trans ?_
  have hv := mul_le_mul_of_nonneg_left hVariation (by norm_num only : (0 : ℝ) ≤ 2 * (6 * 10 ^ 12))
  linarith only [hv, hSquare]

/-- Nonnegative weight attached to a prime power in the unshifted
small-lag sum, equal to its von Mangoldt weight divided by the square root. -/
public noncomputable def finite027SmallWeight (m : ℕ) : ℝ :=
  Real.exp (Real.log m / 2) * (ArithmeticFunction.vonMangoldt m / (m : ℝ))

/-- Integer ticks on scale 10^6 for the positive prime-power weight.
The logarithm is rounded upward and the scaled square root downward. -/
private def smallWeightTick (m : ℕ) : ℕ :=
  if IsPrimePow m then
    let p := m.minFac
    ⌈10000000000 * Analysis.rationalLogUpper p (p.log2 + 1) 12 / ((m * 100000000).sqrt : ℚ)⌉₊
  else 0

private theorem small_weight_log_upper (p : ℕ) (hp : 0 < p) :
    Real.log p ≤ (Analysis.rationalLogUpper p (p.log2 + 1) 12 : ℝ) := by
  have hpow : (p : ℚ) < (2 : ℚ) ^ (p.log2 + 1) := by exact_mod_cast Nat.lt_log2_self
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have hd : (0 : ℚ) < 2 ^ (p.log2 + 1) := pow_pos (by norm_num only) _
  have hlt : (p : ℚ) / 2 ^ (p.log2 + 1) < 1 := (div_lt_one hd).mpr hpow
  have hpos := div_pos hpq hd
  have harg : |1 - (p : ℚ) / 2 ^ (p.log2 + 1)| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hlt.le)]
    linarith only [hpos]
  simpa only [Rat.cast_natCast] using (Analysis.rationalLogBounds_sound hpq _ 12 harg).2

private theorem small_weight_as_sqrt {m : ℕ} (hm : 0 < m) :
    finite027SmallWeight m = ArithmeticFunction.vonMangoldt m / Real.sqrt m := by
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have hexp : Real.exp (Real.log m / 2) = Real.sqrt m := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hm₀]
    congr 1
    ring
  have hroot : Real.sqrt m / (m : ℝ) = (Real.sqrt m)⁻¹ := by
    calc
      _ = Real.sqrt m / (Real.sqrt m * Real.sqrt m) :=
        congrArg (fun z : ℝ ↦ Real.sqrt m / z) (Real.mul_self_sqrt hm₀.le).symm
      _ = _ := by rw [← div_div, div_self (Real.sqrt_pos_of_pos hm₀).ne', one_div]
  rw [finite027SmallWeight, hexp]
  calc
    _ = ArithmeticFunction.vonMangoldt m * (Real.sqrt m / (m : ℝ)) := by ring
    _ = _ := by rw [hroot, div_eq_mul_inv]

private theorem small_weight_tick_sound {m : ℕ} (hm : 0 < m) :
    finite027SmallWeight m ≤ (smallWeightTick m : ℝ) / 1000000 := by
  rw [small_weight_as_sqrt hm, ArithmeticFunction.vonMangoldt_apply, smallWeightTick]
  by_cases hp : IsPrimePow m
  · rw [ite_eq_left hp, ite_eq_left hp]
    let p := m.minFac
    let q := Analysis.rationalLogUpper p (p.log2 + 1) 12
    let r := (m * 100000000).sqrt
    have hq := small_weight_log_upper p (Nat.minFac_pos m)
    have hq₀ : 0 ≤ (q : ℝ) := (Real.log_nonneg (by exact_mod_cast Nat.minFac_pos m)).trans hq
    have hr : 0 < r := Nat.sqrt_pos.mpr (Nat.mul_pos hm (by decide))
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hrsq : (r : ℝ) * r ≤ (m : ℝ) * 100000000 := by exact_mod_cast Nat.sqrt_le (m * 100000000)
    have hroot : (r : ℝ) / 10000 ≤ Real.sqrt m := by
      apply (sq_le_sq₀ (div_nonneg hrR.le (by norm_num only)) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt hmR.le]
      nlinarith only [hrsq]
    have ht := (Rat.cast_le (K := ℝ)).mpr (Nat.le_ceil ((10000000000 : ℚ) * q / (r : ℚ)))
    simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] at ht
    change Real.log p / Real.sqrt m ≤ (⌈(10000000000 : ℚ) * q / (r : ℚ)⌉₊ : ℝ) / 1000000
    calc
      _ ≤ (q : ℝ) / Real.sqrt m := div_le_div_of_nonneg_right hq (Real.sqrt_nonneg _)
      _ ≤ (q : ℝ) / ((r : ℝ) / 10000) :=
        div_le_div_of_nonneg_left hq₀ (div_pos hrR (by norm_num only)) hroot
      _ = ((10000000000 * (q : ℝ)) / r) / 1000000 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right ht (by norm_num only)
  · rw [ite_eq_right hp, ite_eq_right hp, zero_div, Nat.cast_zero, zero_div]

private theorem small_floor_exp_eight : ⌊Real.exp 8⌋₊ ≤ 2980 := by
  have hx :=
    Analysis.gamma_exp_taylor_lower_valid (t := 8) (n := 34) (by norm_num only) (by norm_num only)
  have hq : (1 / 2981 : ℚ) < Analysis.gammaExpTaylorLower 8 34 := by decide +kernel
  have h := ((Rat.cast_lt (K := ℝ)).mpr hq).trans_le hx
  have hi : (2981 : ℝ)⁻¹ < (Real.exp 8)⁻¹ := by
    simpa only [one_div, Rat.cast_inv, Rat.cast_ofNat, Real.exp_neg] using h
  have he := (inv_lt_inv₀ (by norm_num only : (0 : ℝ) < 2981) (Real.exp_pos _)).mp hi
  exact Nat.le_of_lt_succ ((Nat.floor_lt (Real.exp_pos 8).le).mpr he)

private def smallWeightBlock (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 331, smallWeightTick (2 + (331 * j + i))

private def smallWeightBlockCap (j : ℕ) : ℕ :=
  (#[33643205, 15622452, 11024608, 10185554, 8285336, 7404394, 7462551, 6170660, 6976590])[j]?.getD
    0

private theorem small_weight_block_check (j : Fin 9) :
    smallWeightBlock j ≤ smallWeightBlockCap j := by fin_cases j <;> decide +kernel

private theorem small_weight_tick_sum (n : ℕ) :
    (∑ i ∈ Finset.range (331 * n), smallWeightTick (2 + i)) =
      ∑ j ∈ Finset.range n, smallWeightBlock j := by
  induction n with
  | zero => simp only [Nat.mul_zero, Finset.sum_range_zero]
  | succ n
    ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ (f := smallWeightBlock), ih]
    rfl

/-- The total positive weight in the small-lag sum is at most 107.
The interval endpoint is bounded by 2980, and nine integer blocks
certify the weight sum without enumerating prime powers in the statement. -/
public theorem finite027_small_weight_sum :
    (∑ m ∈ Finset.Ioc 1 ⌊Real.exp 8⌋₊, finite027SmallWeight m) ≤ 107 := by
  have hp :
    (∑ m ∈ Finset.Ioc 1 ⌊Real.exp 8⌋₊, smallWeightTick m) ≤
      (∑ m ∈ Finset.Ioc 1 2980, smallWeightTick m) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hm ↦
        Finset.mem_Ioc.mpr
          ⟨(Finset.mem_Ioc.mp hm).1, (Finset.mem_Ioc.mp hm).2.trans small_floor_exp_eight⟩)
      (fun _ _ _ ↦ Nat.zero_le _)
  have hsum : (∑ m ∈ Finset.Ioc 1 2980, smallWeightTick m) ≤ 107000000 := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range]
    change (∑ i ∈ Finset.range (331 * 9), smallWeightTick (2 + i)) ≤ _
    rw [small_weight_tick_sum]
    refine (Finset.sum_le_sum (g := smallWeightBlockCap) ?_).trans ?_
    · intro j hj
      exact small_weight_block_check ⟨j, Finset.mem_range.mp hj⟩
    · decide +kernel
  have hbound : ((∑ m ∈ Finset.Ioc 1 ⌊Real.exp 8⌋₊, smallWeightTick m : ℕ) : ℝ) ≤ 107000000 := by
    exact_mod_cast hp.trans hsum
  calc
    _ ≤ ∑ m ∈ Finset.Ioc 1 ⌊Real.exp 8⌋₊, (smallWeightTick m : ℝ) / 1000000 :=
      Finset.sum_le_sum fun m hm ↦
        small_weight_tick_sound (zero_lt_one.trans (Finset.mem_Ioc.mp hm).1)
    _ ≤ _ := by
      rw [← Finset.sum_div, ← Nat.cast_sum]
      apply (div_le_iff₀ (by norm_num only)).mpr
      norm_num only
      exact hbound

/-- The block-mean calculation suffices for the required initial
contribution if its interval mass is at least 22.643. The error assumptions refer to
the original fine grid. The weight cap is certified. -/
public theorem finite027_small_sum_of_coarse
    (hPrefix :
      ∀ i ≤ 36160,
        |∑ j ∈ Finset.range i, ((finite027StairSample j : ℝ) - finite027HeightMean (j / 8))| ≤
          6 * 10 ^ 12)
    (hVariation : gridVariation 36160 (fun i ↦ finite027HeightMean (i / 8)) ≤ 2.1 * 10 ^ 15)
    (hSquare :
      ∑ i ∈ Finset.range 36160, ((finite027StairSample i : ℝ) - finite027HeightMean (i / 8)) ^ 2 ≤
        4 * 10 ^ 27)
    (hCoarse :
      (22.643 : ℝ) ≤
        ∑ m ∈ Finset.Ioc 1 ⌊Real.exp 8⌋₊,
          finite027CoarseCorrelation (Real.log m) * finite027SmallWeight m) :
    (22.64 : ℝ) ≤
      ∑ m ∈ Finset.Ioc 1 ⌊Real.exp 8⌋₊,
        (Real.exp (Real.log m / 2) * finite027StairCorrelation (Real.log m)) *
          (ArithmeticFunction.vonMangoldt m / (m : ℝ)) := by
  let I := Finset.Ioc 1 ⌊Real.exp 8⌋₊
  let w := finite027SmallWeight
  calc
    _ ≤ (22.643 : ℝ) - 0.000023 * 107 := by norm_num only
    _ ≤ (∑ m ∈ I, finite027CoarseCorrelation (Real.log m) * w m) - 0.000023 * ∑ m ∈ I, w m :=
      sub_le_sub hCoarse (mul_le_mul_of_nonneg_left finite027_small_weight_sum (by norm_num only))
    _ = ∑ m ∈ I, (finite027CoarseCorrelation (Real.log m) - 0.000023) * w m := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hm
      have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hlo.le
      have hlog₀ := Real.log_nonneg hm₁
      have hm' := (Nat.cast_le.mpr hhi).trans (Nat.floor_le (Real.exp_pos (8 : ℝ)).le)
      have hlog₈ := (Real.log_le_log (zero_lt_one.trans_le hm₁) hm').trans_eq (Real.log_exp _)
      have he := (abs_le.mp (finite027_coarse_corr_error hlog₀ hlog₈ hPrefix hVariation hSquare)).1
      have hw : 0 ≤ w m :=
        mul_nonneg (Real.exp_pos _).le
          (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
      have h' :
        finite027CoarseCorrelation (Real.log m) - 0.000023 ≤
          finite027StairCorrelation (Real.log m) := by
        linarith only [he]
      have h := mul_le_mul_of_nonneg_right h' hw
      unfold w finite027SmallWeight at h
      exact h.trans_eq (by ring)

end PseudoPrime.PrimeTestBounds.MillerRabin
