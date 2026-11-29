/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorLowPrimePowers

/-! # Rational enclosures for the low Abel contribution -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Positive rational reciprocal bounds follow from checking the two squares. -/
private theorem inv_root_bounds {x lo hi : ℝ} (hx : 0 < x) (hl : 0 < lo) (hh : 0 < hi)
    (hlo : x ≤ (lo⁻¹) ^ 2) (hhi : (hi⁻¹) ^ 2 ≤ x) :
    lo ≤ x ^ (-1 / 2 : ℝ) ∧ x ^ (-1 / 2 : ℝ) ≤ hi := by
  rw [neg_div, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  have h₁ := Real.sqrt_le_iff.mpr ⟨(inv_pos.mpr hl).le, hlo⟩
  have h₂ : hi⁻¹ ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hhi
  have hp := Real.sqrt_pos.2 hx
  have l := (inv_le_inv₀ (inv_pos.mpr hl) hp).mpr h₁
  have u := (inv_le_inv₀ hp (inv_pos.mpr hh)).mpr h₂
  simpa only [inv_inv] using And.intro l u

/-- Taylor enclosure for the logarithm at 2. -/
private theorem log_2 :
    (6931471790 / 10000000000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 6931471821 / 10000000000 := by
  simpa only [Rat.cast_ofNat, Rat.cast_div] using
    Analysis.rationalLogIntervalCheck_sound (N := 2) (j := 1) (n := 48) (lo :=
      6931471790 / 10000000000) (hi := 6931471821 / 10000000000) (by decide +kernel)

/-- Reciprocal square-root enclosure at 2. -/
private theorem root_2 :
    (7071067811 / 10000000000 : ℝ) ≤ (2 : ℝ) ^ (-1 / 2 : ℝ) ∧
      (2 : ℝ) ^ (-1 / 2 : ℝ) ≤ 7071067812 / 10000000000 :=
  inv_root_bounds (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
    (by norm_num only)

/-- Taylor enclosure for the logarithm at 3. -/
private theorem log_3 :
    (10986122871 / 10000000000 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 10986122902 / 10000000000 := by
  simpa only [Rat.cast_ofNat, Rat.cast_div] using
    Analysis.rationalLogIntervalCheck_sound (N := 3) (j := 1) (n := 48) (lo :=
      10986122871 / 10000000000) (hi := 10986122902 / 10000000000) (by decide +kernel)

/-- Reciprocal square-root enclosure at 3. -/
private theorem root_3 :
    (5773502691 / 10000000000 : ℝ) ≤ (3 : ℝ) ^ (-1 / 2 : ℝ) ∧
      (3 : ℝ) ^ (-1 / 2 : ℝ) ≤ 5773502692 / 10000000000 :=
  inv_root_bounds (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
    (by norm_num only)

/-- Taylor enclosure for the logarithm at 4. -/
private theorem log_4 :
    (13862943596 / 10000000000 : ℝ) ≤ Real.log 4 ∧ Real.log 4 ≤ 13862943627 / 10000000000 := by
  simpa only [Rat.cast_ofNat, Rat.cast_div] using
    Analysis.rationalLogIntervalCheck_sound (N := 4) (j := 2) (n := 48) (lo :=
      13862943596 / 10000000000) (hi := 13862943627 / 10000000000) (by decide +kernel)

/-- Reciprocal square-root enclosure at 4. -/
private theorem root_4 :
    (5000000000 / 10000000000 : ℝ) ≤ (4 : ℝ) ^ (-1 / 2 : ℝ) ∧
      (4 : ℝ) ^ (-1 / 2 : ℝ) ≤ 5000000001 / 10000000000 :=
  inv_root_bounds (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
    (by norm_num only)

/-- Taylor enclosure for the logarithm at 5. -/
private theorem log_5 :
    (16094379109 / 10000000000 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ 16094379140 / 10000000000 := by
  simpa only [Rat.cast_ofNat, Rat.cast_div] using
    Analysis.rationalLogIntervalCheck_sound (N := 5) (j := 2) (n := 48) (lo :=
      16094379109 / 10000000000) (hi := 16094379140 / 10000000000) (by decide +kernel)

/-- Reciprocal square-root enclosure at 5. -/
private theorem root_5 :
    (4472135954 / 10000000000 : ℝ) ≤ (5 : ℝ) ^ (-1 / 2 : ℝ) ∧
      (5 : ℝ) ^ (-1 / 2 : ℝ) ≤ 4472135955 / 10000000000 :=
  inv_root_bounds (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
    (by norm_num only)

/-- Taylor enclosure for the logarithm at 7. -/
private theorem log_7 :
    (19459101475 / 10000000000 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ 19459101506 / 10000000000 := by
  simpa only [Rat.cast_ofNat, Rat.cast_div] using
    Analysis.rationalLogIntervalCheck_sound (N := 7) (j := 3) (n := 48) (lo :=
      19459101475 / 10000000000) (hi := 19459101506 / 10000000000) (by decide +kernel)

/-- Reciprocal square-root enclosure at 7. -/
private theorem root_7 :
    (3779644730 / 10000000000 : ℝ) ≤ (7 : ℝ) ^ (-1 / 2 : ℝ) ∧
      (7 : ℝ) ^ (-1 / 2 : ℝ) ≤ 3779644731 / 10000000000 :=
  inv_root_bounds (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
    (by norm_num only)

/-- Taylor enclosure for the logarithm at 8. -/
private theorem log_8 :
    (20794415401 / 10000000000 : ℝ) ≤ Real.log 8 ∧ Real.log 8 ≤ 20794415432 / 10000000000 := by
  simpa only [Rat.cast_ofNat, Rat.cast_div] using
    Analysis.rationalLogIntervalCheck_sound (N := 8) (j := 3) (n := 48) (lo :=
      20794415401 / 10000000000) (hi := 20794415432 / 10000000000) (by decide +kernel)

/-- Reciprocal square-root enclosure at 8. -/
private theorem root_8 :
    (3535533905 / 10000000000 : ℝ) ≤ (8 : ℝ) ^ (-1 / 2 : ℝ) ∧
      (8 : ℝ) ^ (-1 / 2 : ℝ) ≤ 3535533906 / 10000000000 :=
  inv_root_bounds (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
    (by norm_num only)

/-- Taylor enclosure for the logarithm at 9. -/
private theorem log_9 :
    (21972245758 / 10000000000 : ℝ) ≤ Real.log 9 ∧ Real.log 9 ≤ 21972245789 / 10000000000 := by
  simpa only [Rat.cast_ofNat, Rat.cast_div] using
    Analysis.rationalLogIntervalCheck_sound (N := 9) (j := 3) (n := 48) (lo :=
      21972245758 / 10000000000) (hi := 21972245789 / 10000000000) (by decide +kernel)

/-- Reciprocal square-root enclosure at 9. -/
private theorem root_9 :
    (3333333333 / 10000000000 : ℝ) ≤ (9 : ℝ) ^ (-1 / 2 : ℝ) ∧
      (9 : ℝ) ^ (-1 / 2 : ℝ) ≤ 3333333334 / 10000000000 :=
  inv_root_bounds (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
    (by norm_num only)

/-- Taylor enclosure for the logarithm at 11. -/
private theorem log_11 :
    (23978952712 / 10000000000 : ℝ) ≤ Real.log 11 ∧ Real.log 11 ≤ 23978952743 / 10000000000 := by
  simpa only [Rat.cast_ofNat, Rat.cast_div] using
    Analysis.rationalLogIntervalCheck_sound (N := 11) (j := 3) (n := 48) (lo :=
      23978952712 / 10000000000) (hi := 23978952743 / 10000000000) (by decide +kernel)

/-- Reciprocal square-root enclosure at 11. -/
private theorem root_11 :
    (3015113445 / 10000000000 : ℝ) ≤ (11 : ℝ) ^ (-1 / 2 : ℝ) ∧
      (11 : ℝ) ^ (-1 / 2 : ℝ) ≤ 3015113446 / 10000000000 :=
  inv_root_bounds (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
    (by norm_num only)

/-- Taylor enclosure for the logarithm at 13. -/
private theorem log_13 :
    (25649493559 / 10000000000 : ℝ) ≤ Real.log 13 ∧ Real.log 13 ≤ 25649493590 / 10000000000 := by
  simpa only [Rat.cast_ofNat, Rat.cast_div] using
    Analysis.rationalLogIntervalCheck_sound (N := 13) (j := 3) (n := 48) (lo :=
      25649493559 / 10000000000) (hi := 25649493590 / 10000000000) (by decide +kernel)

/-- Reciprocal square-root enclosure at 13. -/
private theorem root_13 :
    (2773500981 / 10000000000 : ℝ) ≤ (13 : ℝ) ^ (-1 / 2 : ℝ) ∧
      (13 : ℝ) ^ (-1 / 2 : ℝ) ≤ 2773500982 / 10000000000 :=
  inv_root_bounds (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
    (by norm_num only)

/-- Taylor enclosure for the logarithm at 16. -/
private theorem log_16 :
    (27725887207 / 10000000000 : ℝ) ≤ Real.log 16 ∧ Real.log 16 ≤ 27725887238 / 10000000000 := by
  simpa only [Rat.cast_ofNat, Rat.cast_div] using
    Analysis.rationalLogIntervalCheck_sound (N := 16) (j := 4) (n := 48) (lo :=
      27725887207 / 10000000000) (hi := 27725887238 / 10000000000) (by decide +kernel)

/-- Reciprocal square-root enclosure at 16. -/
private theorem root_16 :
    (2500000000 / 10000000000 : ℝ) ≤ (16 : ℝ) ^ (-1 / 2 : ℝ) ∧
      (16 : ℝ) ^ (-1 / 2 : ℝ) ≤ 2500000001 / 10000000000 :=
  inv_root_bounds (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
    (by norm_num only)

/-- Taylor enclosure for the logarithm at 17. -/
private theorem log_17 :
    (28332133425 / 10000000000 : ℝ) ≤ Real.log 17 ∧ Real.log 17 ≤ 28332133456 / 10000000000 := by
  simpa only [Rat.cast_ofNat, Rat.cast_div] using
    Analysis.rationalLogIntervalCheck_sound (N := 17) (j := 4) (n := 48) (lo :=
      28332133425 / 10000000000) (hi := 28332133456 / 10000000000) (by decide +kernel)

/-- Reciprocal square-root enclosure at 17. -/
private theorem root_17 :
    (2425356250 / 10000000000 : ℝ) ≤ (17 : ℝ) ^ (-1 / 2 : ℝ) ∧
      (17 : ℝ) ^ (-1 / 2 : ℝ) ≤ 2425356251 / 10000000000 :=
  inv_root_bounds (by norm_num only) (by norm_num only) (by norm_num only) (by norm_num only)
    (by norm_num only)

/-- Lower bounds for the two Abel coefficients contributed by the index 2. -/
private theorem coefficient_2 :
    (3220161862 / 10000000000 : ℝ) ≤
        ((2 : ℝ) ^ (-1 / 2 : ℝ) - (17 : ℝ) ^ (-1 / 2 : ℝ)) * Real.log 2 ∧
      (1365680825 / 10000000000 : ℝ) ≤
        ((17 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 17 - (2 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 2) *
          Real.log 2 := by
  have hq : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num only)
  have ha := mul_le_mul_of_nonneg_right (sub_le_sub root_2.1 root_17.2) hq
  have h₁ :=
    mul_le_mul root_17.1 log_17.1 (by norm_num only)
      ((by norm_num only : (0 : ℝ) ≤ 2425356250 / 10000000000).trans root_17.1)
  have h₂ :=
    mul_le_mul root_2.2 log_2.2
      ((by norm_num only : (0 : ℝ) ≤ 6931471790 / 10000000000).trans log_2.1) (by norm_num only)
  have hb := mul_le_mul_of_nonneg_right (sub_le_sub h₁ h₂) hq
  have hma :=
    mul_le_mul_of_nonneg_left log_2.1
      (by norm_num only : 0 ≤ (7071067811 / 10000000000 - 2425356251 / 10000000000 : ℝ))
  have hmb :=
    mul_le_mul_of_nonneg_left log_2.1
      (by norm_num only :
        0 ≤
          (2425356250 / 10000000000 * (28332133425 / 10000000000) -
              7071067812 / 10000000000 * (6931471821 / 10000000000) :
            ℝ))
  exact ⟨by linarith only [ha, hma], by linarith only [hb, hmb]⟩

/-- Lower bounds for the two Abel coefficients contributed by the index 3. -/
private theorem coefficient_3 :
    (3678314817 / 10000000000 : ℝ) ≤
        ((3 : ℝ) ^ (-1 / 2 : ℝ) - (17 : ℝ) ^ (-1 / 2 : ℝ)) * Real.log 3 ∧
      (580848041 / 10000000000 : ℝ) ≤
        ((17 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 17 - (3 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 3) *
          Real.log 3 := by
  have hq : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num only)
  have ha := mul_le_mul_of_nonneg_right (sub_le_sub root_3.1 root_17.2) hq
  have h₁ :=
    mul_le_mul root_17.1 log_17.1 (by norm_num only)
      ((by norm_num only : (0 : ℝ) ≤ 2425356250 / 10000000000).trans root_17.1)
  have h₂ :=
    mul_le_mul root_3.2 log_3.2
      ((by norm_num only : (0 : ℝ) ≤ 10986122871 / 10000000000).trans log_3.1) (by norm_num only)
  have hb := mul_le_mul_of_nonneg_right (sub_le_sub h₁ h₂) hq
  have hma :=
    mul_le_mul_of_nonneg_left log_3.1
      (by norm_num only : 0 ≤ (5773502691 / 10000000000 - 2425356251 / 10000000000 : ℝ))
  have hmb :=
    mul_le_mul_of_nonneg_left log_3.1
      (by norm_num only :
        0 ≤
          (2425356250 / 10000000000 * (28332133425 / 10000000000) -
              5773502692 / 10000000000 * (10986122902 / 10000000000) :
            ℝ))
  exact ⟨by linarith only [ha, hma], by linarith only [hb, hmb]⟩

/-- Lower bounds for the two Abel coefficients contributed by the index 4. -/
private theorem coefficient_4 :
    (1784607051 / 10000000000 : ℝ) ≤
        ((4 : ℝ) ^ (-1 / 2 : ℝ) - (17 : ℝ) ^ (-1 / 2 : ℝ)) * Real.log 2 ∧
      (-41533468 / 10000000000 : ℝ) ≤
        ((17 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 17 - (4 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 4) *
          Real.log 2 := by
  have hq : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num only)
  have ha := mul_le_mul_of_nonneg_right (sub_le_sub root_4.1 root_17.2) hq
  have h₁ :=
    mul_le_mul root_17.1 log_17.1 (by norm_num only)
      ((by norm_num only : (0 : ℝ) ≤ 2425356250 / 10000000000).trans root_17.1)
  have h₂ :=
    mul_le_mul root_4.2 log_4.2
      ((by norm_num only : (0 : ℝ) ≤ 13862943596 / 10000000000).trans log_4.1) (by norm_num only)
  have hb := mul_le_mul_of_nonneg_right (sub_le_sub h₁ h₂) hq
  have hma :=
    mul_le_mul_of_nonneg_left log_2.1
      (by norm_num only : 0 ≤ (5000000000 / 10000000000 - 2425356251 / 10000000000 : ℝ))
  have hmb :=
    mul_le_mul_of_nonpos_left log_2.2
      (by norm_num only :
        (2425356250 / 10000000000 * (28332133425 / 10000000000) -
              5000000001 / 10000000000 * (13862943627 / 10000000000) :
            ℝ) ≤
          0)
  exact ⟨by linarith only [ha, hma], by linarith only [hb, hmb]⟩

/-- Lower bounds for the two Abel coefficients contributed by the index 5. -/
private theorem coefficient_5 :
    (3294164849 / 10000000000 : ℝ) ≤
        ((5 : ℝ) ^ (-1 / 2 : ℝ) - (17 : ℝ) ^ (-1 / 2 : ℝ)) * Real.log 5 ∧
      (-524795013 / 10000000000 : ℝ) ≤
        ((17 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 17 - (5 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 5) *
          Real.log 5 := by
  have hq : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num only)
  have ha := mul_le_mul_of_nonneg_right (sub_le_sub root_5.1 root_17.2) hq
  have h₁ :=
    mul_le_mul root_17.1 log_17.1 (by norm_num only)
      ((by norm_num only : (0 : ℝ) ≤ 2425356250 / 10000000000).trans root_17.1)
  have h₂ :=
    mul_le_mul root_5.2 log_5.2
      ((by norm_num only : (0 : ℝ) ≤ 16094379109 / 10000000000).trans log_5.1) (by norm_num only)
  have hb := mul_le_mul_of_nonneg_right (sub_le_sub h₁ h₂) hq
  have hma :=
    mul_le_mul_of_nonneg_left log_5.1
      (by norm_num only : 0 ≤ (4472135954 / 10000000000 - 2425356251 / 10000000000 : ℝ))
  have hmb :=
    mul_le_mul_of_nonpos_left log_5.2
      (by norm_num only :
        (2425356250 / 10000000000 * (28332133425 / 10000000000) -
              4472135955 / 10000000000 * (16094379140 / 10000000000) :
            ℝ) ≤
          0)
  exact ⟨by linarith only [ha, hma], by linarith only [hb, hmb]⟩

/-- Lower bounds for the two Abel coefficients contributed by the index 7. -/
private theorem coefficient_7 :
    (2635323693 / 10000000000 : ℝ) ≤
        ((7 : ℝ) ^ (-1 / 2 : ℝ) - (17 : ℝ) ^ (-1 / 2 : ℝ)) * Real.log 7 ∧
      (-940453239 / 10000000000 : ℝ) ≤
        ((17 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 17 - (7 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 7) *
          Real.log 7 := by
  have hq : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num only)
  have ha := mul_le_mul_of_nonneg_right (sub_le_sub root_7.1 root_17.2) hq
  have h₁ :=
    mul_le_mul root_17.1 log_17.1 (by norm_num only)
      ((by norm_num only : (0 : ℝ) ≤ 2425356250 / 10000000000).trans root_17.1)
  have h₂ :=
    mul_le_mul root_7.2 log_7.2
      ((by norm_num only : (0 : ℝ) ≤ 19459101475 / 10000000000).trans log_7.1) (by norm_num only)
  have hb := mul_le_mul_of_nonneg_right (sub_le_sub h₁ h₂) hq
  have hma :=
    mul_le_mul_of_nonneg_left log_7.1
      (by norm_num only : 0 ≤ (3779644730 / 10000000000 - 2425356251 / 10000000000 : ℝ))
  have hmb :=
    mul_le_mul_of_nonpos_left log_7.2
      (by norm_num only :
        (2425356250 / 10000000000 * (28332133425 / 10000000000) -
              3779644731 / 10000000000 * (19459101506 / 10000000000) :
            ℝ) ≤
          0)
  exact ⟨by linarith only [ha, hma], by linarith only [hb, hmb]⟩

/-- Lower bounds for the two Abel coefficients contributed by the index 8. -/
private theorem coefficient_8 :
    (769516509 / 10000000000 : ℝ) ≤
        ((8 : ℝ) ^ (-1 / 2 : ℝ) - (17 : ℝ) ^ (-1 / 2 : ℝ)) * Real.log 2 ∧
      (-332977089 / 10000000000 : ℝ) ≤
        ((17 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 17 - (8 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 8) *
          Real.log 2 := by
  have hq : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num only)
  have ha := mul_le_mul_of_nonneg_right (sub_le_sub root_8.1 root_17.2) hq
  have h₁ :=
    mul_le_mul root_17.1 log_17.1 (by norm_num only)
      ((by norm_num only : (0 : ℝ) ≤ 2425356250 / 10000000000).trans root_17.1)
  have h₂ :=
    mul_le_mul root_8.2 log_8.2
      ((by norm_num only : (0 : ℝ) ≤ 20794415401 / 10000000000).trans log_8.1) (by norm_num only)
  have hb := mul_le_mul_of_nonneg_right (sub_le_sub h₁ h₂) hq
  have hma :=
    mul_le_mul_of_nonneg_left log_2.1
      (by norm_num only : 0 ≤ (3535533905 / 10000000000 - 2425356251 / 10000000000 : ℝ))
  have hmb :=
    mul_le_mul_of_nonpos_left log_2.2
      (by norm_num only :
        (2425356250 / 10000000000 * (28332133425 / 10000000000) -
              3535533906 / 10000000000 * (20794415432 / 10000000000) :
            ℝ) ≤
          0)
  exact ⟨by linarith only [ha, hma], by linarith only [hb, hmb]⟩

/-- Lower bounds for the two Abel coefficients contributed by the index 9. -/
private theorem coefficient_9 :
    (997514778 / 10000000000 : ℝ) ≤
        ((9 : ℝ) ^ (-1 / 2 : ℝ) - (17 : ℝ) ^ (-1 / 2 : ℝ)) * Real.log 3 ∧
      (-497155287 / 10000000000 : ℝ) ≤
        ((17 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 17 - (9 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 9) *
          Real.log 3 := by
  have hq : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num only)
  have ha := mul_le_mul_of_nonneg_right (sub_le_sub root_9.1 root_17.2) hq
  have h₁ :=
    mul_le_mul root_17.1 log_17.1 (by norm_num only)
      ((by norm_num only : (0 : ℝ) ≤ 2425356250 / 10000000000).trans root_17.1)
  have h₂ :=
    mul_le_mul root_9.2 log_9.2
      ((by norm_num only : (0 : ℝ) ≤ 21972245758 / 10000000000).trans log_9.1) (by norm_num only)
  have hb := mul_le_mul_of_nonneg_right (sub_le_sub h₁ h₂) hq
  have hma :=
    mul_le_mul_of_nonneg_left log_3.1
      (by norm_num only : 0 ≤ (3333333333 / 10000000000 - 2425356251 / 10000000000 : ℝ))
  have hmb :=
    mul_le_mul_of_nonpos_left log_3.2
      (by norm_num only :
        (2425356250 / 10000000000 * (28332133425 / 10000000000) -
              3333333334 / 10000000000 * (21972245789 / 10000000000) :
            ℝ) ≤
          0)
  exact ⟨by linarith only [ha, hma], by linarith only [hb, hmb]⟩

/-- Lower bounds for the two Abel coefficients contributed by the index 11. -/
private theorem coefficient_11 :
    (1414175986 / 10000000000 : ℝ) ≤
        ((11 : ℝ) ^ (-1 / 2 : ℝ) - (17 : ℝ) ^ (-1 / 2 : ℝ)) * Real.log 11 ∧
      (-859344750 / 10000000000 : ℝ) ≤
        ((17 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 17 - (11 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 11) *
          Real.log 11 := by
  have hq : 0 ≤ Real.log 11 := Real.log_nonneg (by norm_num only)
  have ha := mul_le_mul_of_nonneg_right (sub_le_sub root_11.1 root_17.2) hq
  have h₁ :=
    mul_le_mul root_17.1 log_17.1 (by norm_num only)
      ((by norm_num only : (0 : ℝ) ≤ 2425356250 / 10000000000).trans root_17.1)
  have h₂ :=
    mul_le_mul root_11.2 log_11.2
      ((by norm_num only : (0 : ℝ) ≤ 23978952712 / 10000000000).trans log_11.1) (by norm_num only)
  have hb := mul_le_mul_of_nonneg_right (sub_le_sub h₁ h₂) hq
  have hma :=
    mul_le_mul_of_nonneg_left log_11.1
      (by norm_num only : 0 ≤ (3015113445 / 10000000000 - 2425356251 / 10000000000 : ℝ))
  have hmb :=
    mul_le_mul_of_nonpos_left log_11.2
      (by norm_num only :
        (2425356250 / 10000000000 * (28332133425 / 10000000000) -
              3015113446 / 10000000000 * (23978952743 / 10000000000) :
            ℝ) ≤
          0)
  exact ⟨by linarith only [ha, hma], by linarith only [hb, hmb]⟩

/-- Lower bounds for the two Abel coefficients contributed by the index 13. -/
private theorem coefficient_13 :
    (892973600 / 10000000000 : ℝ) ≤
        ((13 : ℝ) ^ (-1 / 2 : ℝ) - (17 : ℝ) ^ (-1 / 2 : ℝ)) * Real.log 13 ∧
      (-621584386 / 10000000000 : ℝ) ≤
        ((17 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 17 - (13 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 13) *
          Real.log 13 := by
  have hq : 0 ≤ Real.log 13 := Real.log_nonneg (by norm_num only)
  have ha := mul_le_mul_of_nonneg_right (sub_le_sub root_13.1 root_17.2) hq
  have h₁ :=
    mul_le_mul root_17.1 log_17.1 (by norm_num only)
      ((by norm_num only : (0 : ℝ) ≤ 2425356250 / 10000000000).trans root_17.1)
  have h₂ :=
    mul_le_mul root_13.2 log_13.2
      ((by norm_num only : (0 : ℝ) ≤ 25649493559 / 10000000000).trans log_13.1) (by norm_num only)
  have hb := mul_le_mul_of_nonneg_right (sub_le_sub h₁ h₂) hq
  have hma :=
    mul_le_mul_of_nonneg_left log_13.1
      (by norm_num only : 0 ≤ (2773500981 / 10000000000 - 2425356251 / 10000000000 : ℝ))
  have hmb :=
    mul_le_mul_of_nonpos_left log_13.2
      (by norm_num only :
        (2425356250 / 10000000000 * (28332133425 / 10000000000) -
              2773500982 / 10000000000 * (25649493590 / 10000000000) :
            ℝ) ≤
          0)
  exact ⟨by linarith only [ha, hma], by linarith only [hb, hmb]⟩

/-- Lower bounds for the two Abel coefficients contributed by the index 16. -/
private theorem coefficient_16 :
    (51739104 / 10000000000 : ℝ) ≤
        ((16 : ℝ) ^ (-1 / 2 : ℝ) - (17 : ℝ) ^ (-1 / 2 : ℝ)) * Real.log 2 ∧
      (-41533466 / 10000000000 : ℝ) ≤
        ((17 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 17 - (16 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 16) *
          Real.log 2 := by
  have hq : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num only)
  have ha := mul_le_mul_of_nonneg_right (sub_le_sub root_16.1 root_17.2) hq
  have h₁ :=
    mul_le_mul root_17.1 log_17.1 (by norm_num only)
      ((by norm_num only : (0 : ℝ) ≤ 2425356250 / 10000000000).trans root_17.1)
  have h₂ :=
    mul_le_mul root_16.2 log_16.2
      ((by norm_num only : (0 : ℝ) ≤ 27725887207 / 10000000000).trans log_16.1) (by norm_num only)
  have hb := mul_le_mul_of_nonneg_right (sub_le_sub h₁ h₂) hq
  have hma :=
    mul_le_mul_of_nonneg_left log_2.1
      (by norm_num only : 0 ≤ (2500000000 / 10000000000 - 2425356251 / 10000000000 : ℝ))
  have hmb :=
    mul_le_mul_of_nonpos_left log_2.2
      (by norm_num only :
        (2425356250 / 10000000000 * (28332133425 / 10000000000) -
              2500000001 / 10000000000 * (27725887238 / 10000000000) :
            ℝ) ≤
          0)
  exact ⟨by linarith only [ha, hma], by linarith only [hb, hmb]⟩

/-- Rational lower bound for the alpha coefficient of the finite Abel contribution. -/
public theorem interior_low_alpha :
    (18738491 / 10000000 : ℝ) ≤
      ((2 : ℝ) ^ (-1 / 2 : ℝ) - (17 : ℝ) ^ (-1 / 2 : ℝ)) * Real.log 2 +
        ((3 : ℝ) ^ (-1 / 2 : ℝ) - (17 : ℝ) ^ (-1 / 2 : ℝ)) * Real.log 3 +
        ((4 : ℝ) ^ (-1 / 2 : ℝ) - (17 : ℝ) ^ (-1 / 2 : ℝ)) * Real.log 2 +
        ((5 : ℝ) ^ (-1 / 2 : ℝ) - (17 : ℝ) ^ (-1 / 2 : ℝ)) * Real.log 5 +
        ((7 : ℝ) ^ (-1 / 2 : ℝ) - (17 : ℝ) ^ (-1 / 2 : ℝ)) * Real.log 7 +
        ((8 : ℝ) ^ (-1 / 2 : ℝ) - (17 : ℝ) ^ (-1 / 2 : ℝ)) * Real.log 2 +
        ((9 : ℝ) ^ (-1 / 2 : ℝ) - (17 : ℝ) ^ (-1 / 2 : ℝ)) * Real.log 3 +
        ((11 : ℝ) ^ (-1 / 2 : ℝ) - (17 : ℝ) ^ (-1 / 2 : ℝ)) * Real.log 11 +
        ((13 : ℝ) ^ (-1 / 2 : ℝ) - (17 : ℝ) ^ (-1 / 2 : ℝ)) * Real.log 13 +
        ((16 : ℝ) ^ (-1 / 2 : ℝ) - (17 : ℝ) ^ (-1 / 2 : ℝ)) * Real.log 2 := by
  linarith only [coefficient_2.1, coefficient_3.1, coefficient_4.1, coefficient_5.1,
    coefficient_7.1, coefficient_8.1, coefficient_9.1, coefficient_11.1, coefficient_13.1,
    coefficient_16.1]

/-- Rational lower bound for the beta coefficient of the finite Abel contribution. -/
public theorem interior_low_beta :
    (-191285 / 1000000 : ℝ) ≤
      ((17 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 17 - (2 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 2) * Real.log 2 +
        ((17 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 17 - (3 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 3) * Real.log 3 +
        ((17 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 17 - (4 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 4) * Real.log 2 +
        ((17 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 17 - (5 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 5) * Real.log 5 +
        ((17 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 17 - (7 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 7) * Real.log 7 +
        ((17 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 17 - (8 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 8) * Real.log 2 +
        ((17 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 17 - (9 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 9) * Real.log 3 +
        ((17 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 17 - (11 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 11) *
          Real.log 11 +
        ((17 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 17 - (13 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 13) *
          Real.log 13 +
        ((17 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 17 - (16 : ℝ) ^ (-1 / 2 : ℝ) * Real.log 16) *
          Real.log 2 := by
  linarith only [coefficient_2.2, coefficient_3.2, coefficient_4.2, coefficient_5.2,
    coefficient_7.2, coefficient_8.2, coefficient_9.2, coefficient_11.2, coefficient_13.2,
    coefficient_16.2]

/-- For a nonnegative shifted width, the ten prime-power contributions give
a linear lower bound for the retained integral on [1, 17]. -/
public theorem interior_low_integral_lower {a r : ℝ} (h : 0 ≤ 6 * a - 2 * Real.log r) :
    (18738491 / 10000000 : ℝ) * (6 * a - 2 * Real.log r) - 191285 / 1000000 ≤
      interiorLowIntegral a r := by
  have hα :
    (18738491 / 10000000 : ℝ) ≤
      interiorLowMoment 0 - (17 : ℝ) ^ (-1 / 2 : ℝ) * Chebyshev.psi 17 := by
    have hs := interior_low_boundary_sub (fun n ↦ (n : ℝ) ^ (-1 / 2 : ℝ))
    simp only [Nat.cast_ofNat] at hs
    simp only [interiorLowMoment, pow_zero, mul_one]
    linarith only [hs, interior_low_alpha]
  have hβ :
    (-191285 / 1000000 : ℝ) ≤
      -interiorLowMoment 1 + (17 : ℝ) ^ (-1 / 2 : ℝ) * Chebyshev.psi 17 * Real.log 17 := by
    have hs := interior_low_boundary_sub (fun n ↦ (n : ℝ) ^ (-1 / 2 : ℝ) * Real.log n)
    simp only [Nat.cast_ofNat] at hs
    simp only [interiorLowMoment, pow_one]
    have hsum :
      (∑ n ∈ Finset.Ioc (1 : ℕ) 17,
          (n : ℝ) ^ (-1 / 2 : ℝ) * ArithmeticFunction.vonMangoldt n * Real.log n) =
        ∑ n ∈ Finset.Ioc (1 : ℕ) 17,
          ((n : ℝ) ^ (-1 / 2 : ℝ) * Real.log n) * ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_congr rfl
      intro n _
      ring
    rw [hsum]
    have hb := interior_low_beta
    ring_nf at hs hb ⊢
    linarith only [hs, hb]
  rw [interior_low_integral_eq]
  linarith only [mul_le_mul_of_nonneg_right hα h, hβ]

end PseudoPrime.PrimeTestBounds.MillerRabin
