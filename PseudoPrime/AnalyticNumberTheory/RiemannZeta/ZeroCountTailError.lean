/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroCountTail
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroCountIntegral

/-! # Zero-count errors in the inverse-square tail -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- On a positive bounded interval, the zero count times the inverse-cube
kernel is interval integrable. Multiply the integrable count by a continuous
kernel. -/
theorem zeroCount_invCube_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ zeroCount t * (2 * t⁻¹ ^ 3)) MeasureTheory.volume a b := by
  have hp := zeroCount_integrable ha.le hab
  have hc : ContinuousOn (fun t : ℝ ↦ 2 * t⁻¹ ^ 3) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact
      (continuousAt_const.mul
          ((continuousAt_id.inv₀ (ne_of_gt (lt_of_lt_of_le ha ht.1))).pow 3)).continuousWithinAt
  exact hp.mul_continuousOn hc

/-- A continuous approximation `M` and continuous error bound `E` for the
two-sided zero count give an upper bound for each finite inverse-square tail.
Use the lower count bound at the entrance, the upper bound at the exit, and
integrate the upper bound against the nonnegative inverse-cube kernel. -/
theorem finite_tail_of_count_error {a b : ℝ} {M E : ℝ → ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hM : ContinuousOn M (Set.Icc a b)) (hE : ContinuousOn E (Set.Icc a b))
    (hQ : ∀ t ∈ Set.Icc a b, |zeroCount t - M t| ≤ E t) :
    (∑ ρ ∈ (zerosUpTo b).filter (fun ρ ↦ a < |ρ.im|),
        (riemannZetaZeroMultiplicity ρ : ℝ) / |ρ.im| ^ 2) ≤
      (M b + E b) / b ^ 2 - (M a - E a) / a ^ 2 + ∫ t in a..b, (M t + E t) * (2 * t⁻¹ ^ 3) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hc : ContinuousOn (fun t : ℝ ↦ 2 * t⁻¹ ^ 3) (Set.Icc a b) := by
    intro t ht
    exact
      (continuousAt_const.mul
          ((continuousAt_id.inv₀ (ne_of_gt (lt_of_lt_of_le ha0 ht.1))).pow 3)).continuousWithinAt
  have hm : IntervalIntegrable (fun t ↦ (M t + E t) * (2 * t⁻¹ ^ 3)) MeasureTheory.volume a b :=
    ((hM.add hE).mul hc).intervalIntegrable_of_Icc hab
  have hint :=
    intervalIntegral.integral_mono_on hab (zeroCount_invCube_integrable ha0 hab) hm
      (fun t ht ↦ by
        have h := (abs_le.mp (hQ t ht)).2
        have hk : 0 ≤ 2 * t⁻¹ ^ 3 :=
          mul_nonneg (by norm_num only) (pow_nonneg (inv_nonneg.mpr (lt_of_lt_of_le ha0 ht.1).le) 3)
        exact mul_le_mul_of_nonneg_right (show zeroCount t ≤ M t + E t by linarith only [h]) hk)
  have hQa := abs_le.mp (hQ a ⟨le_rfl, hab⟩)
  have hQb := abs_le.mp (hQ b ⟨hab, le_rfl⟩)
  have hda :=
    div_le_div_of_nonneg_right (show M a - E a ≤ zeroCount a by linarith only [hQa.1]) (sq_nonneg a)
  have hdb :=
    div_le_div_of_nonneg_right (show zeroCount b ≤ M b + E b by linarith only [hQb.2]) (sq_nonneg b)
  rw [finite_tail_abel ha hab]
  linarith only [hint, hda, hdb]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
