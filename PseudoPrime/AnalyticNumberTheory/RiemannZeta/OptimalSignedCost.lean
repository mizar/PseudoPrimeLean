/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSignedLog
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalCountCost

/-! # Uniform endpoint costs for both logarithmic window orientations -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The spectral scale conditions imply a small width and bound
the inverse square root at every point within two log units. -/
private theorem window_inverse_bound {L H t : ℝ} (hl : 43 ≤ L) (hh : 0 < H) (hm : H * L ≤ 0.000001)
    (hk : Real.log (1 / H) ≤ L / 2) (ht : L - 2 ≤ t) :
    H ≤ 0.000001 ∧ Real.exp (-(t / 2)) ≤ 3 * H := by
  have h := Real.exp_le_exp.mpr hk
  rw [Real.exp_log (one_div_pos.mpr hh)] at h
  have he : Real.exp (-(L / 2)) ≤ H := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _), mul_comm]
    exact (div_le_iff₀ hh).mp h
  refine ⟨by linarith only [hh, hm, mul_le_mul_of_nonneg_left hl hh.le], ?_⟩
  calc
    _ ≤ Real.exp (1 + -(L / 2)) := Real.exp_le_exp.mpr (by linarith only [ht])
    _ ≤ _ := by
      rw [Real.exp_add]
      exact
        mul_le_mul (by linarith only [Real.exp_one_lt_d9]) he (Real.exp_pos _).le (by norm_num only)

/-- A uniform primitive bound of two costs at most one billionth
of H after normalization, since the exponential is a cube. -/
private theorem window_primitive_cost {T t H : ℝ} (hh : 0 < H) (hs : H ≤ 0.000001)
    (he : Real.exp (-(t / 2)) ≤ 3 * H) (hv : |signedPrimitive T (Real.exp t)| ≤ 2) :
    |logPrimitive T t| ≤ 0.000000001 * H := by
  have h₁ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le he 3)
      (zero_le_two : (0 : ℝ) ≤ 2)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hs 2) hh.le
  rw [logPrimitive, abs_mul, abs_of_pos (Real.exp_pos _),
    show -(3 / 2 : ℝ) * t = (↑(3 : ℕ) : ℝ) * -(t / 2) by
      norm_num only [Nat.cast_ofNat]; ring,
    Real.exp_natCast_mul]
  exact
    (mul_le_mul_of_nonneg_left hv (pow_nonneg (Real.exp_pos _).le 3)).trans
      (by linarith only [h₁, h₂, hh])

/-- Bounding log(2π) by eight and using the endpoint cost controls
the continuous correction throughout the window. -/
private theorem window_correction_cost {T t H : ℝ} (hs : H ≤ 0.000001)
    (he : Real.exp (-(t / 2)) ≤ 3 * H) (hv : |logPrimitive T t| ≤ 0.000000001 * H) :
    |logCorrection T t| ≤ 0.00003 := by
  have hl : |Real.log (2 * Real.pi)| ≤ 8 := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith only [Real.pi_gt_three]))]
    linarith only [Real.log_le_sub_one_of_pos (mul_pos two_pos Real.pi_pos), Real.pi_lt_four]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (by norm_num only : (0 : ℝ) < 3 / 2)]
  linarith only [mul_le_mul_of_nonneg_right hl (Real.exp_pos (-(t / 2))).le, hs, he, hv]

/-- One common truncation threshold works for every affine cell of
either orientation inside the log window. The endpoint errors and
continuous correction together cost less than 0.000031. -/
theorem signed_window_eventually (hRH : RiemannHypothesis) {L H : ℝ} (hl : 43 ≤ L) (hh : 0 < H)
    (hm : H * L ≤ 0.000001) (hk : Real.log (1 / H) ≤ L / 2) :
    ∀ᶠ T in Filter.atTop,
      ∀ a m : ℝ,
        |m| = H / 48 →
          Set.uIcc a (a + m) ⊆ Set.Icc (L - 2) (L + 2) →
          |∫ v in (0 : ℝ)..1, movingError (a + m * v) + signedPhases T (a + m * v)| ≤ 0.000031 := by
  filter_upwards [signed_primitive_bound hRH (Real.exp (L + 2))] with T hb a m ha hi
  have hv (t : ℝ) (ht : t ∈ Set.uIcc a (a + m)) : |logPrimitive T t| ≤ 0.000000001 * H := by
    obtain ⟨hs, he⟩ := window_inverse_bound hl hh hm hk (hi ht).1
    have hp : 2 < Real.exp t := by linarith only [Real.add_one_le_exp t, (hi ht).1, hl]
    exact window_primitive_cost hh hs he (hb.2 _ hp (Real.exp_le_exp.mpr (hi ht).2))
  have hc (t : ℝ) (ht : t ∈ Set.uIcc a (a + m)) : |logCorrection T t| ≤ 0.00003 := by
    obtain ⟨hs, he⟩ := window_inverse_bound hl hh hm hk (hi ht).1
    exact window_correction_cost hs he (hv t ht)
  have hp : 0 < |m| := ha.symm ▸ div_pos hh (by norm_num only : (0 : ℝ) < 48)
  apply (signed_unit_bound hRH hb.1 (abs_pos.mp hp) hv hc).trans
  rw [← le_sub_iff_add_le, div_le_iff₀ hp, ha]
  linarith only [hh]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
