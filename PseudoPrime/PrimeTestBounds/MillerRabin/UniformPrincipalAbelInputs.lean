/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterAbelEnvelope
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Scalar Abel upper bounds for the selected uniform cutoffs -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Certified logarithm and square-root endpoints bound the full principal
series under RH. The variation error uses the positive lower root endpoint. -/
private theorem full_le_of_endpoints {X L s t F : ℝ} (hRH : RiemannHypothesis) (hX : 1 ≤ X)
    (hs : 0 < s) (hlo : s ≤ Real.sqrt X) (hhi : Real.sqrt X ≤ t) (hlog : Real.log X ≤ L)
    (hF :
      t * (35091 / 100000 : ℝ) + (231 / 5000 : ℝ) * ((203 / 1000) * (27 / 25 : ℝ) ^ 5) +
          ((1839 / 1000 : ℝ) * (L + 21 / 8) + 2) * ((251 / 500 : ℝ) * (27 / 25 : ℝ) ^ 5) / s ≤
        F) :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) X n).re ≤ F := by
  have hmain :=
    (mul_le_mul_of_nonneg_left refined_six_pole_half_upper (Real.sqrt_nonneg X)).trans
      (mul_le_mul_of_nonneg_right hhi (by norm_num only))
  have hn : 0 ≤ ((1839 / 1000 : ℝ) * (L + 21 / 8) + 2) * ((251 / 500 : ℝ) * (27 / 25 : ℝ) ^ 5) := by
    have hL := (Real.log_nonneg hX).trans hlog
    exact
      mul_nonneg
        (add_nonneg (mul_nonneg (by norm_num only) (add_nonneg hL (by norm_num only)))
          (by norm_num only))
        (by norm_num only)
  have hnum :
    ((1839 / 1000 : ℝ) * (Real.log X + 21 / 8) + 2) * ((251 / 500 : ℝ) * (27 / 25 : ℝ) ^ 5) ≤
      ((1839 / 1000 : ℝ) * (L + 21 / 8) + 2) * ((251 / 500 : ℝ) * (27 / 25 : ℝ) ^ 5) := by
    nlinarith only [hlog]
  have he :=
    (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg X)).trans
      (div_le_div_of_nonneg_left hn hs hlo)
  have hf := (abs_le.mp (target028_full_principal_error hRH hX)).2
  linarith only [hmain, he, hf, hF]

/-- The Abel envelope gives the stated full principal upper bound at cutoff 136. -/
public theorem uniform_abel_upper136 (hRH : RiemannHypothesis) :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 136 n).re ≤
      5109298 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 136 8 48 0 (49126548958 / 10000000000) = true by
          decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hl
  exact
    full_le_of_endpoints (X := 136) (s := 116619037896 / 10000000000) (t :=
      116619037897 / 10000000000) hRH (by norm_num only) (by norm_num only)
      (Real.le_sqrt_of_sq_le (by norm_num only))
      (Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩) hl (by norm_num only)

/-- The Abel envelope gives the stated full principal upper bound at cutoff 243. -/
public theorem uniform_abel_upper243 (hRH : RiemannHypothesis) :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 243 n).re ≤
      6284965 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 243 8 48 0 (54930614534 / 10000000000) = true by
          decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hl
  exact
    full_le_of_endpoints (X := 243) (s := 155884572681 / 10000000000) (t :=
      155884572682 / 10000000000) hRH (by norm_num only) (by norm_num only)
      (Real.le_sqrt_of_sq_le (by norm_num only))
      (Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩) hl (by norm_num only)

/-- The Abel envelope gives the stated full principal upper bound at cutoff 292. -/
public theorem uniform_abel_upper292 (hRH : RiemannHypothesis) :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 292 n).re ≤
      6755459 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 292 9 48 0 (56767538123 / 10000000000) = true by
          decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hl
  exact
    full_le_of_endpoints (X := 292) (s := 170880074906 / 10000000000) (t :=
      170880074907 / 10000000000) hRH (by norm_num only) (by norm_num only)
      (Real.le_sqrt_of_sq_le (by norm_num only))
      (Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩) hl (by norm_num only)

/-- The Abel envelope gives the stated full principal upper bound at cutoff 328. -/
public theorem uniform_abel_upper328 (hRH : RiemannHypothesis) :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 328 n).re ≤
      7080974 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 328 9 48 0 (57930136184 / 10000000000) = true by
          decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hl
  exact
    full_le_of_endpoints (X := 328) (s := 181107702762 / 10000000000) (t :=
      181107702763 / 10000000000) hRH (by norm_num only) (by norm_num only)
      (Real.le_sqrt_of_sq_le (by norm_num only))
      (Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩) hl (by norm_num only)

/-- The Abel envelope gives the stated full principal upper bound at cutoff 350. -/
public theorem uniform_abel_upper350 (hRH : RiemannHypothesis) :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 350 n).re ≤
      7272617 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 350 9 48 0 (58579331645 / 10000000000) = true by
          decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hl
  exact
    full_le_of_endpoints (X := 350) (s := 187082869338 / 10000000000) (t :=
      187082869339 / 10000000000) hRH (by norm_num only) (by norm_num only)
      (Real.le_sqrt_of_sq_le (by norm_num only))
      (Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩) hl (by norm_num only)

/-- The Abel envelope gives the stated full principal upper bound at cutoff 378. -/
public theorem uniform_abel_upper378 (hRH : RiemannHypothesis) :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 378 n).re ≤
      7509337 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 378 9 48 0 (59348942057 / 10000000000) = true by
          decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hl
  exact
    full_le_of_endpoints (X := 378) (s := 194422220952 / 10000000000) (t :=
      194422220953 / 10000000000) hRH (by norm_num only) (by norm_num only)
      (Real.le_sqrt_of_sq_le (by norm_num only))
      (Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩) hl (by norm_num only)

/-- The Abel envelope gives the stated full principal upper bound at cutoff 411. -/
public theorem uniform_abel_upper411 (hRH : RiemannHypothesis) :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 411 n).re ≤
      7778926 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 411 9 48 0 (60185932245 / 10000000000) = true by
          decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hl
  exact
    full_le_of_endpoints (X := 411) (s := 202731349327 / 10000000000) (t :=
      202731349328 / 10000000000) hRH (by norm_num only) (by norm_num only)
      (Real.le_sqrt_of_sq_le (by norm_num only))
      (Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩) hl (by norm_num only)

/-- The Abel envelope gives the stated full principal upper bound at cutoff 499. -/
public theorem uniform_abel_upper499 (hRH : RiemannHypothesis) :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 499 n).re ≤
      8455202 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 499 9 48 0 (62126061058 / 10000000000) = true by
          decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hl
  exact
    full_le_of_endpoints (X := 499) (s := 223383079036 / 10000000000) (t :=
      223383079037 / 10000000000) hRH (by norm_num only) (by norm_num only)
      (Real.le_sqrt_of_sq_le (by norm_num only))
      (Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩) hl (by norm_num only)

/-- The Abel envelope gives the stated full principal upper bound at cutoff 598. -/
public theorem uniform_abel_upper598 (hRH : RiemannHypothesis) :
    (∑' n : ℕ, refinedSixPoleKernel.summand (1 : DirichletCharacter ℂ 1) 598 n).re ≤
      9155529 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 598 10 48 0 (63935907640 / 10000000000) = true by
          decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hl
  exact
    full_le_of_endpoints (X := 598) (s := 244540385212 / 10000000000) (t :=
      244540385213 / 10000000000) hRH (by norm_num only) (by norm_num only)
      (Real.le_sqrt_of_sq_le (by norm_num only))
      (Real.sqrt_le_iff.mpr ⟨by norm_num only, by norm_num only⟩) hl (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
