/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleWindow
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPackedBand
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TrianglePhase

/-! # Phase, mass and smoothing loss for the optimal triangular bound -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- After scaling by 8π and exp(L/2), both smoothing losses and the
elementary remainder are covered by half a cubic for L ≥ 13. -/
private theorem scaled_loss {L t : ℝ} (hl : 13 ≤ L) (hu : t + 2 ≤ L) :
    8 * Real.pi * triangleLoss L (triangleScale L t) * Real.exp (L / 2) ≤ L ^ 3 / 2 := by
  have hp : 0 ≤ L := by linarith only [hl]
  have hπ := Real.pi_pos
  have he := Real.exp_pos (L / 2)
  have ha : triangleScale L t * Real.exp (L / 2) ≤ L / 2 := by
    unfold triangleScale
    rw [← div_div, div_mul_cancel₀ _ he.ne']
    apply (div_le_iff₀ (mul_pos two_pos hπ)).mpr
    linarith only [hu, mul_le_mul_of_nonneg_right Real.pi_gt_three.le hp]
  have heq :
    8 * Real.pi * triangleLoss L (triangleScale L t) * Real.exp (L / 2) =
      triangleScale L t * Real.exp (L / 2) * (4.04 * L + 0.51 * L ^ 2) + 16 * Real.pi := by
    unfold triangleLoss
    rw [mul_add, mul_add, show (8 : ℝ) * Real.pi = 4 * (2 * Real.pi) by ring, mul_assoc 4,
      mul_div_cancel₀ _ (mul_pos two_pos hπ).ne',
      show (4 : ℝ) * (2 * Real.pi) = 8 * Real.pi by ring,
      mul_div_cancel₀ _ (mul_pos (by norm_num only : (0 : ℝ) < 8) hπ).ne', add_mul,
      mul_assoc (8 * Real.pi) (2 / Real.exp (L / 2)), div_mul_cancel₀ _ he.ne']
    ring
  rw [heq]
  have hm :=
    mul_le_mul_of_nonneg_right ha
      (show 0 ≤ 4.04 * L + 0.51 * L ^ 2 by linarith only [hp, sq_nonneg L])
  linarith only [hm, mul_le_mul_of_nonneg_right hl (sq_nonneg L), mul_le_mul_of_nonneg_right hl hp,
    hl, Real.pi_lt_four]

/-- Divide the cubic bound by the exponential lower bound, preserving
the factor 8π used for the main term comparison. -/
private theorem loss_le {L t k : ℝ} (hl : 13 ≤ L) (hu : t + 2 ≤ L) (hk : 0 < k)
    (he : k * L ^ 3 ≤ Real.exp (L / 2)) :
    8 * Real.pi * triangleLoss L (triangleScale L t) ≤ 1 / (2 * k) := by
  apply (le_div_iff₀ (mul_pos two_pos hk)).mpr
  apply (mul_le_mul_iff_left₀ (Real.exp_pos (L / 2))).mp
  linarith only [mul_le_mul_of_nonneg_right (scaled_loss hl hu) hk.le, he]

/-- Apply the quadratic lower bound to each member of the selected
set before summing. The loss is proportional to the sum of heights. -/
theorem band_mass_lower {n : ℕ} {g : Fin n → ℝ} {A B M P D : ℝ} (hg : BandData g A B M P D)
    (a : ℝ) : M - a ^ 2 / 36 * D ≤ triangleMass g a := by
  obtain ⟨_, hp, _, hr, hh, _⟩ := hg
  apply
    (sub_le_sub hr
        (mul_le_mul_of_nonneg_left hh (div_nonneg (sq_nonneg a) (by norm_num only)))).trans
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [div_sub' (hp i).ne']
  apply div_le_div_of_nonneg_right _ (hp i).le
  linarith only [Analysis.triangleModulus_lower (a * g i)]

/-- The phase bound on the selected interval applies throughout both triangular
averages, because the displaced logarithm stays in that range. -/
theorem band_phase_average_le {n : ℕ} {g : Fin n → ℝ} {A B M P D L b : ℝ}
    (hg : BandData g A B M P D) (hl : A + 0.01 ≤ L) (hu : L + 0.01 ≤ B) (hb : |b| ≤ 0.0066) :
    |trianglePhaseAverage g L b| ≤ P := by
  have hw (v : ℝ) (hv : v ∈ Set.Ioc (0 : ℝ) 1) :
    ‖2 * (1 - v) * zeroHeadPhase g (L + b * v)‖ ≤ 2 * (1 - v) * P := by
    have hs := mul_le_mul hb hv.2 (le_of_lt hv.1) (by norm_num only)
    rw [← abs_of_nonneg hv.1.le] at hs
    have hd : |b * v| ≤ 0.0066 := by
      rw [abs_mul]; linarith only [hs]
    have he :=
      hg.2.2.2.2.2 (L + b * v) (by linarith only [hl, (abs_le.mp hd).1])
        (by linarith only [hu, (abs_le.mp hd).2])
    have hp := mul_nonneg two_pos.le (sub_nonneg.mpr hv.2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left he hp
  have hc : Continuous (fun v : ℝ ↦ 2 * (1 - v) * P) :=
    (continuous_const.mul (continuous_const.sub continuous_id')).mul continuous_const
  have hi : (∫ v in (0 : ℝ)..1, 2 * (1 - v) * P) = P := by
    have hd (v : ℝ) : HasDerivAt (fun u ↦ (2 * u - u ^ 2) * P) (2 * (1 - v) * P) v := by
      convert (((hasDerivAt_id' v).const_mul 2).sub (hasDerivAt_pow 2 v)).mul_const P using 1
      norm_num only [Nat.cast_ofNat]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hd v) (hc.intervalIntegrable _ _)]
    ring
  rw [trianglePhaseAverage, ← Real.norm_eq_abs]
  apply le_trans _ hi.le
  exact
    intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Filter.Eventually.of_forall hw)
      (hc.intervalIntegrable _ _)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
