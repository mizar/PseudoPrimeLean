/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDualCellBounds
public import PseudoPrime.Analysis.IntegerIntervalPowers
import PseudoPrime.Analysis.IntegerIntervalFiniteSums
import PseudoPrime.Analysis.ExponentialFixedPointBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDualCellBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDualData
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedDualPolynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Shared coefficient enclosures for the Appendix B certificate -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The internal scale used for exponential powers and the signed
autocorrelation. The final rounded rows can use a coarser common scale. -/
@[expose] def refinedDualCoeffScale : ℤ := 2 ^ 128

private theorem dual_coeff_scale_pos : 0 < refinedDualCoeffScale := by decide

private def dualExpBase : Analysis.IntegerInterval :=
  ⟨350645507818115264816701038121920780389, 350645507818115264816701038121920780390⟩

private def dualExpBaseSum : ℚ :=
  ∑ j ∈ Finset.range 32, (3 / 100 : ℚ) ^ j / (j.factorial : ℚ)

private theorem dual_exp_base_checked :
    (dualExpBase.lower : ℚ) / refinedDualCoeffScale ≤ dualExpBaseSum ∧
      dualExpBaseSum + (3 / 100 : ℚ) ^ 32 / ((32 : ℕ).factorial : ℚ) * 2 ≤
        (dualExpBase.upper : ℚ) / refinedDualCoeffScale := by
  decide +kernel

private theorem dual_exp_base_contains :
    dualExpBase.Contains refinedDualCoeffScale (Real.exp (3 / 100)) := by
  have hL := (Rat.cast_le (K := ℝ)).mpr dual_exp_base_checked.1
  have hU := (Rat.cast_le (K := ℝ)).mpr dual_exp_base_checked.2
  simp only [dualExpBaseSum, Rat.cast_sum, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_natCast] at hL hU
  refine ⟨hL.trans (Real.sum_le_exp_of_nonneg (by norm_num only) 32), ?_⟩
  exact (Analysis.exp_le_taylor_add_two_next (n := 32) (by norm_num only)
    (by norm_num only)).trans hU

private def dualExpTable : Array Analysis.IntegerInterval :=
  Analysis.intervalPowerTable refinedDualCoeffScale dualExpBase 480

private def dualExpAt (n : ℕ) : Analysis.IntegerInterval :=
  (dualExpTable[n]?).getD ⟨0, 0⟩

private theorem dual_exp_at_contains {n : ℕ} (hn : n ≤ 480) :
    (dualExpAt n).Contains refinedDualCoeffScale (Real.exp ((n : ℝ) * (3 / 100))) := by
  rw [Real.exp_natCast_mul]
  exact Analysis.interval_power_table_contains dual_coeff_scale_pos dual_exp_base_contains hn

private def dualLagTerm (k i : ℕ) : Analysis.IntegerInterval :=
  (dualExpAt (i + (i + k))).scale (refinedDualJumpNum i * refinedDualJumpNum (i + k))

private def dualLagSum (k : ℕ) : Analysis.IntegerInterval :=
  ⟨∑ i ∈ Finset.range (241 - k), (dualLagTerm k i).lower,
    ∑ i ∈ Finset.range (241 - k), (dualLagTerm k i).upper⟩

private theorem dual_lag_term_contains {k i : ℕ} (hi : i ∈ Finset.range (241 - k)) :
    (dualLagTerm k i).Contains refinedDualCoeffScale
      ((refinedDualJumpNum i : ℝ) * (refinedDualJumpNum (i + k) : ℝ) *
        (Real.exp ((i : ℝ) * (3 / 100)) * Real.exp (((i + k : ℕ) : ℝ) * (3 / 100)))) := by
  have hk : i + k ≤ 240 := Nat.le_of_lt_succ (Nat.add_lt_of_lt_sub (Finset.mem_range.mp hi))
  have hn : i + (i + k) ≤ 480 := Nat.add_le_add ((Nat.le_add_right i k).trans hk) hk
  have hx := Analysis.IntegerInterval.scale_contains
    (k := refinedDualJumpNum i * refinedDualJumpNum (i + k)) (dual_exp_at_contains hn)
  have he : (((i + (i + k) : ℕ) : ℝ) * (3 / 100)) =
      (i : ℝ) * (3 / 100) + ((i + k : ℕ) : ℝ) * (3 / 100) := by
    rw [Nat.cast_add, add_mul]
  rw [← Real.exp_add, ← he]
  simpa only [dualLagTerm, Int.cast_mul] using hx

/-- An outward integer enclosure of a cosine coefficient. The product of
its two exponential factors is taken from one shared table; integer
autocorrelation sums are divided by the squared level denominator once. -/
def refinedDualCosInterval (k : ℕ) : Analysis.IntegerInterval :=
  (dualLagSum k).scaleRatio (if k = 0 then 4 else 8) (3000000000 ^ 2)

private theorem dual_lag_scaled_eq (k : ℕ) :
    ((if k = 0 then 4 else 8 : ℤ) : ℝ) *
        (∑ i ∈ Finset.range (241 - k),
          (refinedDualJumpNum i : ℝ) * (refinedDualJumpNum (i + k) : ℝ) *
            (Real.exp ((i : ℝ) * (3 / 100)) *
              Real.exp (((i + k : ℕ) : ℝ) * (3 / 100)))) / (3000000000 : ℝ) ^ 2 =
      refinedDualCosCoeff k := by
  rw [refinedDualCosCoeff, dualLagCoeff, Finset.mul_sum, Finset.sum_div, Finset.mul_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← refined_dual_jump_num_cast, ← refined_dual_jump_num_cast]
  split <;> norm_num only [Int.cast_ofNat] <;> ring

/-- Every computed coefficient interval contains the exact cosine
coefficient appearing in the analytic Taylor cell. -/
theorem refined_dual_cos_interval_contains (k : ℕ) :
    (refinedDualCosInterval k).Contains refinedDualCoeffScale (refinedDualCosCoeff k) := by
  have hs := Analysis.finite_sum_explicit_contains (Finset.range (241 - k)) (dualLagTerm k)
    _ refinedDualCoeffScale (fun _ hi ↦ dual_lag_term_contains hi)
  have hc := Analysis.IntegerInterval.scaleRatio_contains
    (p := if k = 0 then 4 else 8) (d := 3000000000 ^ 2) dual_coeff_scale_pos (by decide) hs
  simpa only [refinedDualCosInterval, dualLagSum, Int.cast_pow, Int.cast_ofNat,
    dual_lag_scaled_eq] using hc

/-- The signed `r`th derivative coefficient is the cosine coefficient
multiplied by the negative `r`th power of the frequency magnitude. -/
def refinedDualRowInterval (r k : ℕ) : Analysis.IntegerInterval :=
  (refinedDualCosInterval k).scaleRatio (-((3 * (k : ℤ)) ^ r)) (100 ^ r)

/-- The computed row interval contains the exact coefficient used in the
analytic derivative. The rational frequency power is scaled outwards. -/
theorem refined_dual_row_interval_contains (r k : ℕ) :
    (refinedDualRowInterval r k).Contains refinedDualCoeffScale (refinedDualRow r k) := by
  have h := Analysis.IntegerInterval.scaleRatio_contains dual_coeff_scale_pos
    (pow_pos (by decide : (0 : ℤ) < 100) r) (refined_dual_cos_interval_contains k)
    (p := -((3 * (k : ℤ)) ^ r))
  have he : ((-((3 * (k : ℤ)) ^ r) : ℤ) : ℝ) * refinedDualCosCoeff k /
      ((100 ^ r : ℤ) : ℝ) = refinedDualRow r k := by
    simp only [refinedDualRow, Int.cast_neg, Int.cast_pow, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat]
    calc
      _ = -refinedDualCosCoeff k * ((3 * (k : ℝ)) ^ r / 100 ^ r) := by ring
      _ = _ := by rw [← div_pow]; congr 2; ring
  exact he ▸ h

/-- Test a proposed integer row value at positive scale `G`. The interval
ends must both lie within one integer unit of the proposed value. -/
def refinedDualWeightCheck (G a : ℤ) (r k : ℕ) : Bool :=
  let I := refinedDualRowInterval r k
  decide ((a - 1) * refinedDualCoeffScale ≤ I.lower * G ∧
    I.upper * G ≤ (a + 1) * refinedDualCoeffScale)

/-- A successful row check proves the coefficient error required by the
rational cell checker. Cross-multiplication uses both positive scales. -/
theorem refined_dual_weight_check_sound {G a : ℤ} {r k : ℕ} (hG : 0 < G)
    (hcheck : refinedDualWeightCheck G a r k = true) :
    |refinedDualRow r k - (a : ℝ) / G| ≤ 1 / (G : ℝ) := by
  let I := refinedDualRowInterval r k
  have hj := refined_dual_row_interval_contains r k
  have hc : (a - 1) * refinedDualCoeffScale ≤ I.lower * G ∧
      I.upper * G ≤ (a + 1) * refinedDualCoeffScale := of_decide_eq_true hcheck
  have hGr : (0 : ℝ) < G := Int.cast_pos.mpr hG
  have hHr : (0 : ℝ) < refinedDualCoeffScale := Int.cast_pos.mpr dual_coeff_scale_pos
  have hl : ((a : ℝ) - 1) / G ≤ (I.lower : ℝ) / refinedDualCoeffScale :=
    (div_le_div_iff₀ hGr hHr).mpr (by exact_mod_cast hc.1)
  have hu : (I.upper : ℝ) / refinedDualCoeffScale ≤ ((a : ℝ) + 1) / G :=
    (div_le_div_iff₀ hHr hGr).mpr (by exact_mod_cast hc.2)
  change I.Contains _ _ at hj
  rw [sub_div] at hl
  rw [add_div] at hu
  exact abs_le.mpr ⟨by linarith only [hl, hj.1], by linarith only [hu, hj.2]⟩

private def dualFifthTerms (k : ℕ) : ℤ :=
  let I := refinedDualCosInterval k
  max (-I.lower) I.upper * (3 * (k : ℤ)) ^ 5

/-- Summing the larger absolute bounds on the lag coefficients gives a
rational enclosure of the fifth absolute frequency moment. -/
def refinedDualFifthUpper : ℚ :=
  ((∑ k ∈ Finset.range 241, dualFifthTerms k : ℤ) : ℚ) /
    ((refinedDualCoeffScale : ℚ) * 100 ^ 5)

private theorem dual_cos_abs_interval (k : ℕ) :
    |refinedDualCosCoeff k| ≤ ((max (-(refinedDualCosInterval k).lower)
      (refinedDualCosInterval k).upper : ℤ) : ℝ) / refinedDualCoeffScale := by
  let I := refinedDualCosInterval k
  have hH : (0 : ℝ) ≤ refinedDualCoeffScale := (Int.cast_pos.mpr dual_coeff_scale_pos).le
  have h := refined_dual_cos_interval_contains k
  change I.Contains _ _ at h
  apply abs_le.mpr
  simp only [Int.cast_max, Int.cast_neg]
  have hl := div_le_div_of_nonneg_right (le_max_left (-(I.lower : ℝ)) (I.upper : ℝ)) hH
  have hu := div_le_div_of_nonneg_right (le_max_right (-(I.lower : ℝ)) (I.upper : ℝ)) hH
  rw [neg_div] at hl
  exact ⟨(neg_le_neg hl).trans (by simpa only [neg_neg] using h.1), h.2.trans hu⟩

/-- The computed rational fifth moment bounds the Lagrange remainder in
every cell, so that all centers share this one verified scalar. -/
theorem refined_dual_fifth_upper_valid :
    (∑ k ∈ Finset.range 241, |refinedDualCosCoeff k| * |((k : ℝ) * (3 / 100))| ^ 5) ≤
      (refinedDualFifthUpper : ℝ) := by
  simp only [refinedDualFifthUpper, Rat.cast_div, Rat.cast_intCast, Rat.cast_mul,
    Rat.cast_ofNat, Rat.cast_pow]
  rw [Int.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro k _
  have hk : (0 : ℝ) ≤ (k : ℝ) * (3 / 100) :=
    mul_nonneg (Nat.cast_nonneg _) (by norm_num only)
  rw [abs_of_nonneg hk]
  refine (mul_le_mul_of_nonneg_right (dual_cos_abs_interval k) (pow_nonneg hk _)).trans_eq ?_
  simp only [dualFifthTerms, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
  ring

/-- Certified row data and a rational moment bound can be shared by all
cells. A phase check and a rational margin check then prove each cell
without any remaining real inequality assumptions about its data. -/
theorem refined_dual_numeric_cell {p : ℚ × ℚ} {δ M : ℚ}
    (v : ℤ × ℤ) (weights : ℕ → ℕ → ℤ)
    (hW : ∀ r < 5, ∀ k ≤ 240,
      refinedDualWeightCheck refinedDualWorkingScale (weights r k) r k = true)
    (hM : refinedDualFifthUpper ≤ M) (hV : refinedDualPhaseCheck p v = true)
    (hCheck : refinedDualCellCheck refinedDualWorkingScale v weights M δ p = true) :
    refinedDualTaylorCell δ p := by
  have hG : 0 < refinedDualWorkingScale := by decide
  apply refined_dual_cell_check_sound hG _ v weights (refined_dual_phase_check_sound hV) _ _ hCheck
  · norm_num only [refinedDualWorkingScale, Int.cast_pow, Int.cast_ofNat]
  · exact fun r hr k hk ↦ refined_dual_weight_check_sound hG (hW r hr k hk)
  · exact refined_dual_fifth_upper_valid.trans ((Rat.cast_le (K := ℝ)).mpr hM)

/-- Successful finite checks for the shared data and all decoded cells
prove a single strict bound for the original Fourier objective. -/
theorem refined_dual_fourier_of_checks {δ M : ℚ} (hδ : 0 < δ)
    (weights : ℕ → ℕ → ℤ) (phase : Fin 105 → ℚ × ℚ → ℤ × ℤ)
    (hW : ∀ r < 5, ∀ k ≤ 240,
      refinedDualWeightCheck refinedDualWorkingScale (weights r k) r k = true)
    (hM : refinedDualFifthUpper ≤ M)
    (hc : ∀ (i : Fin 105) (p : ℚ × ℚ),
      p ∈ (refinedDualForest i).intervals i.val (i.val + 1) →
        refinedDualPhaseCheck p (phase i p) = true ∧
          refinedDualCellCheck refinedDualWorkingScale (phase i p) weights M δ p = true) :
    ∃ B : ℝ, 0 ≤ B ∧ B < 320717 / 250000 ∧
      ∀ {F : ℝ → ℂ}, MeasureTheory.Integrable F →
        (∀ t : ℝ, (FourierTransform.fourier F t).im = 0) →
        MeasureTheory.Integrable (refinedFourierObjective F) →
        2 * Real.pi * (∫ t : ℝ, refinedFourierObjective F t) ≤ B * ∫ x : ℝ, ‖F x‖ := by
  apply refined_dual_fourier_of_cells (δ := (δ : ℝ)) (by exact_mod_cast hδ)
  intro i p hp
  exact refined_dual_numeric_cell (phase i p) weights hW hM (hc i p hp).1 (hc i p hp).2

end PseudoPrime.PrimeTestBounds.MillerRabin
