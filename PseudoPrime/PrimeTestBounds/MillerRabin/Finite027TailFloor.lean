/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.Finite027Correlation
import all PseudoPrime.PrimeTestBounds.MillerRabin.Finite027Correlation
import all PseudoPrime.PrimeTestBounds.MillerRabin.Finite027SignedPrefix
import all PseudoPrime.PrimeTestBounds.MillerRabin.Finite027Staircase
import PseudoPrime.Analysis.GammaExpRationalBounds

/-! # A lower bound for the long-lag staircase correlation -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Lower bound on the signed exponential mass of the first j complete slices, in raw units. -/
private def lateSigned (j : ℕ) : ℚ :=
  ((∑ i ∈ Finset.range j, (prefixSliceData i).1 : ℤ) : ℚ) / 10000000000000000

/-- Sum of the certified absolute masses of the first j complete slices. -/
private def lateMass (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, (prefixSliceData i).2

/-- Bound on the loss from a partial slice, using the negative mass directly in slice eight. -/
private def lateCellLoss (j : ℕ) : ℚ :=
  if j = 8 then 34545747550355
  else
    ((prefixSliceData j).2 * Analysis.gammaExpTaylorUpper ((j : ℚ) / 8) -
        ((prefixSliceData j).1 : ℚ) / 10000000000000000) /
      2

/-- Normalized signed prefix floor shared by each group of long-lag slices. -/
private def lateSignedFloor (j : ℕ) : ℚ :=
  if j ≤ 8 then -8 / 10000 else if j = 9 then 24 / 10000 else 19 / 1000

/-- Normalized absolute mass cap for a prefix ending in slice j. -/
private def lateMassCap (j : ℕ) : ℚ :=
  if j ≤ 8 then 15 / 1000 else if j = 9 then 73 / 1000 else 34 / 10

private theorem late_numerics :
    ∀ j : Fin 21,
      lateSignedFloor j * (1280 * 10 ^ 15) ≤ lateSigned j - lateCellLoss j ∧
        (lateMass (j + 1) : ℚ) ≤ lateMassCap j * (1280 * 10 ^ 15) ∧
        (-66 / 10000 : ℚ) ≤
          min ((7856 / 1000 : ℚ) * lateSignedFloor j) ((787 / 100 : ℚ) * lateSignedFloor j) -
            (16 / 1000 : ℚ) * lateMassCap j := by
  decide +kernel

private theorem late_cubic_index {j i : ℕ} (hj : j < 21) (hi : i < 320) : 320 * j + i < 8320 := by
  have h₁ := Nat.mul_le_mul_left 320 (Nat.le_of_lt_succ hj)
  have h₂ := Nat.le_of_lt_succ hi
  have h₃ := Nat.add_le_add h₁ h₂
  exact h₃.trans_lt (by decide)

private theorem late_slice_signed {j : ℕ} (hj : j < 21) :
    ((prefixSliceData j).1 : ℝ) / 10000000000000000 ≤
      ∑ i ∈ Finset.range 320,
        rawStairHeight (320 * j + i) * Real.exp (-((320 * j + i : ℕ) : ℝ) / 2560) := by
  let u := prefixScan (320 * j) 320
  have hd :
    (u.signed, u.mass, u.lateNegative) = ((prefixSliceData j).1, (prefixSliceData j).2, 0) :=
    prefix_slice_matches ⟨j, hj.trans (by decide)⟩
  have hs := congrArg (fun p : ℤ × ℕ × ℕ ↦ p.1) hd
  change u.signed = (prefixSliceData j).1 at hs
  have he := congrArg PrefixScan.signed (prefix_scan_eq (320 * j) 320)
  change u.signed = _ at he
  rw [← hs, he, Int.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  unfold rawStairHeight
  rw [finite027StairSample, ite_eq_left (late_cubic_index hj (Finset.mem_range.mp hi))]
  exact prefix_signed_tick_le _ _

private theorem late_slice_mass {j : ℕ} (hj : j < 21) :
    (∑ i ∈ Finset.range 320, |rawStairHeight (320 * j + i)|) = ((prefixSliceData j).2 : ℝ) := by
  let u := prefixScan (320 * j) 320
  have hd :
    (u.signed, u.mass, u.lateNegative) = ((prefixSliceData j).1, (prefixSliceData j).2, 0) :=
    prefix_slice_matches ⟨j, hj.trans (by decide)⟩
  have hs := congrArg (fun p : ℤ × ℕ × ℕ ↦ p.2.1) hd
  change u.mass = (prefixSliceData j).2 at hs
  have he := congrArg PrefixScan.mass (prefix_scan_eq (320 * j) 320)
  change u.mass = _ at he
  rw [← hs, he, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  unfold rawStairHeight
  rw [finite027StairSample, ite_eq_left (late_cubic_index hj (Finset.mem_range.mp hi)),
    Nat.cast_natAbs, Int.cast_abs]

private theorem late_slice_radial {j : ℕ} (hj : j < 21) :
    (∑ i ∈ Finset.range 320,
        |rawStairHeight (320 * j + i)| * Real.exp (-((320 * j + i : ℕ) : ℝ) / 2560)) ≤
      ((prefixSliceData j).2 : ℝ) * (Analysis.gammaExpTaylorUpper ((j : ℚ) / 8) : ℝ) := by
  have he :=
    Analysis.gamma_exp_taylor_upper_valid (t := (j : ℚ) / 8)
      (div_nonneg (Nat.cast_nonneg _) (by norm_num only))
  simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] at he
  calc
    _ ≤
        ∑ i ∈ Finset.range 320,
          |rawStairHeight (320 * j + i)| * (Analysis.gammaExpTaylorUpper ((j : ℚ) / 8) : ℝ) :=
      by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (Real.exp_le_exp.mpr ?_).trans he
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [Nat.cast_nonneg (α := ℝ) i]
    _ = _ := by rw [← Finset.sum_mul, late_slice_mass hj]

private theorem late_partial_signed {j r : ℕ} (hj : j < 21) (hr : r ≤ 320) :
    -(lateCellLoss j : ℝ) ≤
      ∑ i ∈ Finset.range r,
        rawStairHeight (320 * j + i) * Real.exp (-((320 * j + i : ℕ) : ℝ) / 2560) := by
  by_cases h : j = 8
  · subst j
    have hn : ∑ i ∈ Finset.range 320, (-staircaseCubic (320 * 8 + i)).toNat = 34545747550355 := by
      decide +kernel
    have hpart :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr)
        (fun i _ _ ↦ Nat.zero_le (-staircaseCubic (320 * 8 + i)).toNat)
    rw [hn] at hpart
    have hticks :
      (∑ i ∈ Finset.range r, ((-staircaseCubic (320 * 8 + i)).toNat : ℝ)) ≤ 34545747550355 := by
      exact_mod_cast hpart
    have hterms :
      (∑ i ∈ Finset.range r, -((-staircaseCubic (320 * 8 + i)).toNat : ℝ)) ≤
        ∑ i ∈ Finset.range r,
          rawStairHeight (320 * 8 + i) * Real.exp (-((320 * 8 + i : ℕ) : ℝ) / 2560) := by
      apply Finset.sum_le_sum
      intro i hi
      have hs := late_cubic_index (by decide : 8 < 21) ((Finset.mem_range.mp hi).trans_le hr)
      unfold rawStairHeight
      rw [finite027StairSample, ite_eq_left hs]
      let c := staircaseCubic (320 * 8 + i)
      change -(((-c).toNat : ℕ) : ℝ) ≤ (c : ℝ) * _
      have he := (Real.exp_pos (-((320 * 8 + i : ℕ) : ℝ) / 2560)).le
      rcases le_total 0 c with hc | hc
      · exact (neg_nonpos.mpr (Nat.cast_nonneg _)).trans (mul_nonneg (by exact_mod_cast hc) he)
      · have hcast : -(((-c).toNat : ℕ) : ℝ) = (c : ℝ) := by
          exact_mod_cast
            (congrArg Neg.neg (Int.toNat_of_nonneg (neg_nonneg.mpr hc))).trans (neg_neg c)
        rw [hcast]
        exact
          (mul_one (c : ℝ)).symm.le.trans
            (mul_le_mul_of_nonpos_left
              (Real.exp_le_one_iff.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) (320 * 8 + i)]))
              (by exact_mod_cast hc))
    rw [Finset.sum_neg_distrib] at hterms
    simp only [lateCellLoss]
    exact (neg_le_neg hticks).trans hterms
  · let f (i : ℕ) := rawStairHeight (320 * j + i) * Real.exp (-((320 * j + i : ℕ) : ℝ) / 2560)
    let g (i : ℕ) := |rawStairHeight (320 * j + i)| * Real.exp (-((320 * j + i : ℕ) : ℝ) / 2560)
    have hg (i : ℕ) : f i ≤ g i := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    have ht : ∑ i ∈ Finset.range r, (g i - f i) ≤ ∑ i ∈ Finset.range 320, (g i - f i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr)
        (fun i _ _ ↦ sub_nonneg.mpr (hg i))
    have hu : ∑ i ∈ Finset.range r, -f i ≤ ∑ i ∈ Finset.range r, g i :=
      Finset.sum_le_sum fun i _ ↦ by
        unfold f g
        rw [← neg_mul]
        exact mul_le_mul_of_nonneg_right (neg_le_abs _) (Real.exp_pos _).le
    have h₁ := late_slice_signed hj
    have h₂ := late_slice_radial hj
    change _ ≤ ∑ i ∈ Finset.range 320, f i at h₁
    change ∑ i ∈ Finset.range 320, g i ≤ _ at h₂
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at ht
    rw [Finset.sum_neg_distrib] at hu
    simp only [lateCellLoss, ite_eq_right h, Rat.cast_sub, Rat.cast_div, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_intCast, Rat.cast_ofNat]
    change _ ≤ ∑ i ∈ Finset.range r, f i
    linarith only [ht, hu, h₁, h₂]

private theorem late_prefix_bounds {m j : ℕ} (hj : j < 21) (hlo : 320 * j ≤ m)
    (hhi : m ≤ 320 * (j + 1)) :
    (lateSignedFloor j : ℝ) * (1280 * 10 ^ 15) ≤
        (∑ i ∈ Finset.range m, rawStairHeight i * Real.exp (-(i : ℝ) / 2560)) ∧
      (∑ i ∈ Finset.range m, |rawStairHeight i|) ≤ (lateMassCap j : ℝ) * (1280 * 10 ^ 15) := by
  have h := late_numerics ⟨j, hj⟩
  have h₁ := (Rat.cast_le (K := ℝ)).mpr h.1
  have h₂ := (Rat.cast_le (K := ℝ)).mpr h.2.1
  simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_natCast] at h₁ h₂
  constructor
  · let t := m - 320 * j
    have ht : t ≤ 320 := by
      dsimp only [t]
      rw [Nat.mul_succ] at hhi
      exact (Nat.sub_le_iff_le_add).2 (hhi.trans_eq (Nat.add_comm _ _))
    have he : 320 * j + t = m := Nat.add_sub_of_le hlo
    have hs := prefix_cubic_signed_le (hj.le.trans (by decide : 21 ≤ 26))
    have hs' :
      (lateSigned j : ℝ) ≤
        ∑ i ∈ Finset.range (320 * j), rawStairHeight i * Real.exp (-(i : ℝ) / 2560) := by
      unfold lateSigned rawStairHeight
      simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] using hs
    have hp := late_partial_signed hj ht
    rw [← he, Finset.sum_range_add]
    linarith only [h₁, hs', hp]
  · have hmass :
      (∑ i ∈ Finset.range (320 * (j + 1)), |rawStairHeight i|) = (lateMass (j + 1) : ℝ) := by
      unfold lateMass
      rw [← prefix_mass_sum_eq (hj.trans_le (by decide : 21 ≤ 26)), Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hib := (Finset.mem_range.mp hi).trans_le (Nat.mul_le_mul_left 320 hj)
      unfold rawStairHeight
      rw [finite027StairSample, ite_eq_left (hib.trans (by decide)), Nat.cast_natAbs, Int.cast_abs]
    calc
      _ ≤ ∑ i ∈ Finset.range (320 * (j + 1)), |rawStairHeight i| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hhi) (fun _ _ _ ↦ abs_nonneg _)
      _ = _ := hmass
      _ ≤ _ := h₂

private theorem late_exp_cap {k : ℕ} (hk : k < 36160) : Real.exp ((k : ℝ) / 2560) ≤ 4000000 := by
  have hR : (k : ℝ) ≤ 36160 := by exact_mod_cast hk.le
  calc
    _ ≤ Real.exp 15 := Real.exp_le_exp.mpr (by linarith only [hR])
    _ = Real.exp 1 ^ 15 := by
      rw [← Real.exp_natCast_mul]; norm_num only
    _ ≤ (11 / 4 : ℝ) ^ 15 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num only)) _
    _ ≤ _ := by norm_num only

private theorem late_scale_upper :
    304665448000000 * Real.exp (8320 / 2560 : ℝ) ≤ (7.87 : ℝ) * 10 ^ 15 :=
  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num only))
        (by norm_num only : (0 : ℝ) ≤ 304665448000000)).trans
    staircase_tail_constant

private theorem late_grid_floor {k : ℕ} (hl : 29440 ≤ k) (hk : k < 36160) :
    (-0.0066 : ℝ) ≤ Real.exp ((k : ℝ) / 2560) * finite027StairCorrelation ((k : ℝ) / 1280) := by
  let m := 36160 - k
  let j := min (m / 320) 20
  have hm : m ≤ 6720 := Nat.sub_le_sub_left hl 36160
  have hj : j < 21 := (min_le_right _ _).trans_lt (by decide)
  have hlo : 320 * j ≤ m := by
    calc
      _ ≤ 320 * (m / 320) := Nat.mul_le_mul_left _ (min_le_left _ _)
      _ ≤ _ := by
        rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hhi : m ≤ 320 * (j + 1) := by
    by_cases h : m / 320 ≤ 20
    · dsimp only [j]
      rw [min_eq_left h, Nat.mul_comm]
      exact ((Nat.div_lt_iff_lt_mul (by decide : 0 < 320)).mp (Nat.lt_succ_self _)).le
    · dsimp only [j]
      rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
      exact hm
  obtain ⟨hs, hm'⟩ := late_prefix_bounds hj hlo hhi
  let A := (304665448000000 : ℝ) * Real.exp (8320 / 2560 : ℝ)
  let w := (lateSignedFloor j : ℝ)
  let b := (lateMassCap j : ℝ)
  let S := ∑ i ∈ Finset.range m, rawStairHeight i * Real.exp (-(i : ℝ) / 2560)
  let M := ∑ i ∈ Finset.range m, |rawStairHeight i|
  have ha : 0 ≤ A := mul_nonneg (by norm_num only) (Real.exp_pos _).le
  have hc : min ((7.856 : ℝ) * w) ((7.87 : ℝ) * w) * 10 ^ 15 ≤ A * w := by
    by_cases h : 0 ≤ w
    · exact
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by norm_num only)).trans
          ((by ring : 7.856 * w * 10 ^ 15 = (7.856 * 10 ^ 15) * w).trans_le
            (mul_le_mul_of_nonneg_right finite027_lag_scale_lower h))
    · exact
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by norm_num only)).trans
          ((by ring : 7.87 * w * 10 ^ 15 = (7.87 * 10 ^ 15) * w).trans_le
            (mul_le_mul_of_nonpos_right late_scale_upper (le_of_not_ge h)))
  have hsv : min ((7.856 : ℝ) * w) ((7.87 : ℝ) * w) ≤ A * S / (1280 * 10 ^ 30) := by
    have h₁ := mul_le_mul_of_nonneg_right hc (by norm_num only : 0 ≤ (1280 : ℝ) * 10 ^ 15)
    have h₂ := mul_le_mul_of_nonneg_left hs ha
    apply (le_div_iff₀ (by norm_num only : 0 < (1280 : ℝ) * 10 ^ 30)).mpr
    change _ ≤ A * S
    calc
      _ = min (7.856 * w) (7.87 * w) * 10 ^ 15 * (1280 * 10 ^ 15) := by ring
      _ ≤ (A * w) * (1280 * 10 ^ 15) := h₁
      _ ≤ _ := by simpa only [mul_assoc] using h₂
  have hmv : (4000000 * Real.exp ((k : ℝ) / 2560)) * M / (1280 * 10 ^ 30) ≤ 0.016 * b := by
    have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h₁ := mul_le_mul (late_exp_cap hk) hm' hM (by norm_num only)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (by norm_num only : 0 ≤ (4000000 : ℝ))
    apply (div_le_iff₀ (by norm_num only : 0 < (1280 : ℝ) * 10 ^ 30)).mpr
    calc
      _ = 4000000 * (Real.exp ((k : ℝ) / 2560) * M) := by ring
      _ ≤ 4000000 * (4000000 * (b * (1280 * 10 ^ 15))) := h₂
      _ = _ := by ring
  have he := (abs_le.mp (finite027_stair_lag_error ((by decide : 8320 ≤ 29440).trans hl) hk)).1
  change
    -((4000000 * Real.exp ((k : ℝ) / 2560)) * M / (1280 * 10 ^ 30)) ≤
      Real.exp ((k : ℝ) / 2560) * finite027StairCorrelation ((k : ℝ) / 1280) -
        A * S / (1280 * 10 ^ 30) at he
  have h₃ := (Rat.cast_le (K := ℝ)).mpr (late_numerics ⟨j, hj⟩).2.2
  have hnum : (-0.0066 : ℝ) ≤ min (7.856 * w) (7.87 * w) - 0.016 * b := by
    norm_num only [Rat.cast_min, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_neg,
      Rat.cast_ofNat] at h₃ ⊢
    exact h₃
  linarith only [hsv, hmv, he, hnum]

private theorem late_corr_zero {y : ℝ} (hy : 28.25 ≤ y) : finite027StairCorrelation y = 0 := by
  have hrad : (36160 : ℝ) * (1 / 1280) ≤ |y| := by
    rw [abs_of_nonneg ((by norm_num only : (0 : ℝ) ≤ 28.25).trans hy)]
    exact (by norm_num only : (36160 : ℝ) * (1 / 1280) = 28.25).le.trans hy
  unfold finite027StairCorrelation
  rw [grid_correlation_zero (by norm_num only) rawStairHeight hrad, zero_mul, zero_div]

private theorem late_grid_closed {k : ℕ} (hl : 29440 ≤ k) (hk : k ≤ 36160) :
    (-0.0066 : ℝ) ≤ Real.exp ((k : ℝ) / 2560) * finite027StairCorrelation ((k : ℝ) / 1280) := by
  rcases lt_or_eq_of_le hk with hk' | rfl
  · exact late_grid_floor hl hk'
  rw [late_corr_zero (by norm_num only), mul_zero]
  norm_num only

private theorem late_exp_shift {x d u : ℝ} (hd : d ≤ 1 / 2560)
    (hu : (-0.0066 : ℝ) ≤ Real.exp x * u) : (-0.0067 : ℝ) ≤ Real.exp (x + d) * u := by
  have h :=
    (Real.exp_le_exp.mpr hd).trans
      ((Real.exp_bound_div_one_sub_of_interval (by norm_num only : (0 : ℝ) ≤ 1 / 2560)
            (by norm_num only)).trans
        (by norm_num only : (1 : ℝ) / (1 - 1 / 2560) ≤ 1.01))
  have he := mul_le_mul_of_nonpos_right h (by norm_num only : (-0.0066 : ℝ) ≤ 0)
  calc
    _ ≤ Real.exp d * (-0.0066 : ℝ) := by linarith only [he]
    _ ≤ Real.exp d * (Real.exp x * u) := mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, add_comm d x]

private theorem late_grid_interpolate {k : ℕ} {t : ℝ} (hk : k < 36160) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    finite027StairCorrelation ((1 / 1280 : ℝ) * ((k : ℝ) + t)) =
      (1 - t) * finite027StairCorrelation ((k : ℝ) / 1280) +
        t * finite027StairCorrelation (((k : ℝ) + 1) / 1280) := by
  have h₀ := staircase_corr_interpolate (t := 0) hk le_rfl zero_le_one
  have h₁ := staircase_corr_interpolate (t := 1) hk zero_le_one le_rfl
  simp only [add_zero, sub_zero, one_mul, zero_mul, sub_self, zero_add] at h₀ h₁
  rw [show (1 / 1280 : ℝ) * k = k / 1280 by ring] at h₀
  rw [show (1 / 1280 : ℝ) * ((k : ℝ) + 1) = ((k : ℝ) + 1) / 1280 by ring] at h₁
  rw [staircase_corr_interpolate hk ht₀ ht₁, h₀, h₁]
  ring

/-- The weighted autocorrelation is strictly above -0.007 for
nonnegative arguments from 23 onward. Each integer lag in the
support uses a signed prefix and an absolute error bound; the
interpolation absorbs the change in the exponential weight. -/
public theorem finite027_weighted_corr_tail_floor {y : ℝ} (hy : 23 ≤ y) :
    (-0.007 : ℝ) < Real.exp (y / 2) * finite027StairCorrelation y := by
  by_cases hy' : 28.25 ≤ y
  · rw [late_corr_zero hy', mul_zero]
    norm_num only
  have hy₀ : 0 ≤ y := (by norm_num only : (0 : ℝ) ≤ 23).trans hy
  have hx : 0 ≤ 1280 * y := mul_nonneg (by norm_num only) hy₀
  let k := ⌊1280 * y⌋₊
  let t := 1280 * y - (k : ℝ)
  have hka : 29440 ≤ k := by
    apply (Nat.le_floor_iff hx).mpr
    norm_num only [Nat.cast_ofNat]
    linarith only [hy]
  have hkb : k < 36160 := by
    apply (Nat.floor_lt hx).mpr
    norm_num only [Nat.cast_ofNat]
    linarith only [lt_of_not_ge hy']
  have ht₀ : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hx)
  have ht₁ : t ≤ 1 := by
    dsimp only [t, k]
    linarith only [Nat.lt_floor_add_one (1280 * y)]
  have h₀ := late_grid_closed hka hkb.le
  have h₁ := late_grid_closed (hka.trans (Nat.le_succ k)) hkb
  simp only [Nat.cast_succ] at h₁
  have b₀ := late_exp_shift (d := t / 2560) (by linarith only [ht₁]) h₀
  have b₁ := late_exp_shift (d := (t - 1) / 2560) (by linarith only [ht₁]) h₁
  rw [show (k : ℝ) / 2560 + t / 2560 = y / 2 by
      dsimp only [t]; ring] at b₀
  rw [show ((k : ℝ) + 1) / 2560 + (t - 1) / 2560 = y / 2 by
      dsimp only [t]; ring] at b₁
  have h :=
    add_le_add (mul_le_mul_of_nonneg_left b₀ (sub_nonneg.mpr ht₁))
      (mul_le_mul_of_nonneg_left b₁ ht₀)
  have he : y = (1 / 1280 : ℝ) * ((k : ℝ) + t) := by
    dsimp only [t]; ring
  rw [he, late_grid_interpolate hkb ht₀ ht₁, ← he]
  nlinarith only [h]

end PseudoPrime.PrimeTestBounds.MillerRabin
