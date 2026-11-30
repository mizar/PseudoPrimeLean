/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.HalfLogShiftCoefficient
import PseudoPrime.PrimeTestBounds.MillerRabin.LocalEvenAnchors

/-! # Local shifts on closed logarithmic intervals -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The factor classes whose passing groups localize at half the input logarithm. -/
public abbrev HalfLogFactorShape (n : ℕ) : Prop :=
  FourFactors n ∨ ThreeNonUKT n

/-- Both factor classes admit half-logarithm localization. -/
private theorem factor_half_log {n : ℕ} (hn : 1 < n) (ho : Odd n) (hn' : HalfLogFactorShape n) :
    3 ∣ n ∨ HalfLogPassData n :=
  hn'.elim (four_half_log hn ho) (three_nonuniform_half_log hn ho)

/-- Translate a checked rational anchor and the interval endpoint comparisons
into a coefficient bound for both classes. -/
private theorem half_log_anchor {b d c u v : ℚ} {j : ℕ} (h : (b, d, j) ∈ localEvenAnchors)
    (hu : 0 < (u : ℝ)) (hc : 0 ≤ (c : ℝ)) (hb : 8 ≤ (b : ℝ)) (hd : 0 ≤ (d : ℝ))
    (hdu : 2 * (d : ℝ) ≤ (u : ℝ)) (hcut : (b : ℝ) ^ 2 ≤ (c : ℝ) * (u : ℝ) ^ 2)
    (hlin : (1 / 2 - (d : ℝ) / (v : ℝ)) ^ 2 ≤ (c : ℝ)) : BoundOn HalfLogFactorShape c u v :=
  BoundOn.half_log_shift_from factor_half_log hu hc hb hd hdu (localEvenAnchor_lt h) hcut hlin

/-- Three certified shifts cover the interval from 30.6 to 99. -/
public theorem half_log_shift_to_99 :
    BoundOn HalfLogFactorShape ((559 / 1250 : ℚ) ^ 2) (153 / 5) 99 := by
  have h₁ : BoundOn HalfLogFactorShape ((559 / 1250 : ℚ) ^ 2) (153 / 5) 60 := by
    apply half_log_anchor (b := 8) (d := 324969 / 100000) (j := 3) (List.mem_cons_self)
    all_goals norm_num only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat]
  have h₂ : BoundOn HalfLogFactorShape ((559 / 1250 : ℚ) ^ 2) 60 80 := by
    apply
      half_log_anchor (b := 16) (d := 85669 / 20000) (j := 4)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    all_goals norm_num only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat]
  have h₃ : BoundOn HalfLogFactorShape ((559 / 1250 : ℚ) ^ 2) 80 99 := by
    apply
      half_log_anchor (b := 32) (d := 65379 / 12500) (j := 5)
        (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    all_goals norm_num only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat]
  exact (h₁.join h₂ le_rfl).join h₃ le_rfl

/-- Use a single checked correction for a closed cell at coefficient four twenty-fifths. -/
private theorem half_log_cell_sixteenth {b d u v : ℚ}
    (h : localCorrectionCheck b (d + 1 / 10000000) 4 = true) (hu : 0 < (u : ℝ)) (hb : 8 ≤ (b : ℝ))
    (hd : 0 ≤ (d : ℝ)) (hdu : 2 * (d : ℝ) ≤ (u : ℝ))
    (hcut : (b : ℝ) ^ 2 ≤ (4 / 25 : ℝ) * (u : ℝ) ^ 2)
    (hlin : (1 / 2 - (d : ℝ) / (v : ℝ)) ^ 2 ≤ (4 / 25 : ℝ)) :
    BoundOn HalfLogFactorShape (4 / 25) u v := by
  have hcert := localCorrectionCheck_sound h
  norm_num only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hcert
  apply
    BoundOn.half_log_shift_from factor_half_log hu (by norm_num only) hb hd hdu
      (lt_of_lt_of_le (by linarith only) hcert)
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using hcut
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using hlin

/-- Checked rational shifts give coefficient 0.16 on `[20, 44]`. -/
public theorem half_log_shift_to_44 : BoundOn HalfLogFactorShape (4 / 25) 20 44 := by
  have h₁ : BoundOn HalfLogFactorShape (4 / 25) 20 32 := by
    apply half_log_anchor (b := 8) (d := 324969 / 100000) (j := 3) (List.mem_cons_self)
    all_goals norm_num only [Rat.cast_div, Rat.cast_ofNat]
  have h₂ : BoundOn HalfLogFactorShape (4 / 25) 32 38 := by
    apply
      half_log_anchor (b := 12) (d := 193673 / 50000) (j := 4)
        (List.mem_cons_of_mem _ List.mem_cons_self)
    all_goals norm_num only [Rat.cast_div, Rat.cast_ofNat]
  have h₃ : BoundOn HalfLogFactorShape (4 / 25) 38 40 := by
    apply half_log_cell_sixteenth (b := 15) (d := 4) (by decide +kernel)
    all_goals norm_num only [Rat.cast_div, Rat.cast_ofNat]
  have h₄ : BoundOn HalfLogFactorShape (4 / 25) 40 (85 / 2) := by
    apply
      half_log_anchor (b := 16) (d := 85669 / 20000) (j := 4)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    all_goals norm_num only [Rat.cast_div, Rat.cast_ofNat]
  have h₅ : BoundOn HalfLogFactorShape (4 / 25) (85 / 2) (218 / 5) := by
    apply half_log_cell_sixteenth (b := 17) (d := 109 / 25) (by decide +kernel)
    all_goals norm_num only [Rat.cast_div, Rat.cast_ofNat]
  have h₆ : BoundOn HalfLogFactorShape (4 / 25) (218 / 5) 44 := by
    apply half_log_cell_sixteenth (b := 436 / 25) (d := 22 / 5) (by decide +kernel)
    all_goals norm_num only [Rat.cast_div, Rat.cast_ofNat]
  exact ((((h₁.join h₂ le_rfl).join h₃ le_rfl).join h₄ le_rfl).join h₅ le_rfl).join h₆ le_rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
