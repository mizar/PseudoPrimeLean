/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.Chebyshev
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleCutoff

/-! # Triangular smoothing at the stationary width -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The triangular smoothing scale for logarithmic height L and width parameter t.
The stationary choice satisfies t + 2 log (3t) = L + 3.423658. -/
@[expose]
noncomputable def triangleScale (L t : ℝ) : ℝ :=
  3 * t / (2 * Real.pi * Real.exp (L / 2))

/-- The main contribution at the stationary scale. The constant is the
second moment bound less the square of the first moment bound. -/
@[expose]
noncomputable def triangleMain (t : ℝ) : ℝ :=
  (t ^ 2 / 4 + t + 1.114441474759) / (2 * Real.pi)

/-- For positive t the stationary equation converts the shifted logarithm
in the zero sum into a linear function of t. Cancel the scale first. -/
private theorem stationary_log {L t : ℝ} (ht : 0 < t)
    (hs : t + 2 * Real.log (3 * t) = L + 3.423658) :
    -Real.log (2 * Real.pi * triangleScale L t) = t / 2 - 1.711829 := by
  have hp := mul_pos two_pos Real.pi_pos
  unfold triangleScale
  rw [← div_div, ← mul_div_assoc, mul_div_cancel₀ _ hp.ne',
    Real.log_div (mul_pos (by norm_num only) ht).ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith only [hs]

/-- At the stationary scale the damped reciprocal series accounts for
the quadratic part of the main term, with a uniform finite-cutoff saving. -/
theorem stationary_zero_sum (hRH : RiemannHypothesis) (hm : TriangleLogMoments) {L t : ℝ}
    (ht : 0 < t) (hs : t + 2 * Real.log (3 * t) = L + 3.423658) (ha : triangleScale L t ≤ 0.0066) :
    let a := triangleScale L t
    Summable (triangleZeroWeight a) ∧
      ∑' ρ, triangleZeroWeight a ρ ≤ (t ^ 2 / 4 + 1.114441474759) / (2 * Real.pi) - 7 / 10000 := by
  have hp : 0 < triangleScale L t :=
    div_pos (mul_pos (by norm_num only : (0 : ℝ) < 3) ht)
      (mul_pos (mul_pos two_pos Real.pi_pos) (Real.exp_pos (L / 2)))
  obtain ⟨hi, hu⟩ := triangle_zero_sum_le hRH hm hp ha
  refine ⟨hi, hu.trans_eq ?_⟩
  rw [stationary_log ht hs]
  ring

/-- On the entire range of smoothing scales, the two exponential losses
are controlled by linear functions. Apply the tangent lower bound at -z. -/
private theorem triangle_exp_linear {a z k : ℝ} (ha : 0 ≤ a) (hu : a ≤ 0.0066) (hz : z ≤ k * a)
    (hk : 0 ≤ k) (hc : k ≤ 2 / 3) : Real.exp z ≤ 1 + 1.01 * k * a := by
  have he := Real.add_one_le_exp (-z)
  rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos z)] at he
  have hp : 0 < -z + 1 := by linarith only [hz, mul_le_mul_of_nonneg_right hc ha, hu]
  apply le_of_mul_le_mul_left _ hp
  have hb := mul_nonneg hk ha
  have hka : k * a ≤ 0.0044 := by linarith only [mul_le_mul_of_nonneg_right hc ha, hu]
  have hm := mul_le_mul_of_nonneg_right hz (show 0 ≤ 1 + 1.01 * k * a by linarith only [hb])
  linarith only [he, hm, mul_le_mul_of_nonneg_left hka hb, hb]

/-- The error budget for replacing the two exponentials by 1 at scale a.
The last term bounds the constant and trivial-zero terms of the explicit formula. -/
@[expose]
noncomputable def triangleLoss (L a : ℝ) : ℝ :=
  1.01 * a * L / (2 * Real.pi) + 0.51 * a * L ^ 2 / (8 * Real.pi) + 2 / Real.exp (L / 2)

/-- For t > 10 and t + 2 ≤ L, the undamped quadratic part is at most L²/(8π).
This bound is only needed for the small exponential loss. -/
private theorem stationary_quadratic {L t : ℝ} (ht : 10 ≤ t) (hl : t + 2 ≤ L) :
    (t ^ 2 / 4 + 1.114441474759) / (2 * Real.pi) ≤ L ^ 2 / (8 * Real.pi) := by
  rw [show L ^ 2 / (8 * Real.pi) = L ^ 2 / 4 / (2 * Real.pi) by ring]
  apply div_le_div_of_nonneg_right _ (mul_pos two_pos Real.pi_pos).le
  linarith only [ht, pow_le_pow_left₀ (by linarith only [ht] : 0 ≤ t + 2) hl 2]

/-- Bound the exponential losses and retain the finite-cutoff saving.
This comparison is independent of the representation of the smoothed zero sum. -/
private theorem stationary_loss {L t a S : ℝ} (ht : 10 ≤ t) (hl : t + 2 ≤ L) (ha : 0 ≤ a)
    (hu : a ≤ 0.0066) (hs : S ≤ (t ^ 2 / 4 + 1.114441474759) / (2 * Real.pi) - 7 / 10000) :
    t / (2 * Real.pi) * Real.exp (2 * a / 3) + Real.exp (a / 6) * S + 2 / Real.exp (L / 2) ≤
      triangleMain t + triangleLoss L a - 7 / 10000 := by
  have hp := mul_pos two_pos Real.pi_pos
  have ht0 : 0 ≤ t := by linarith only [ht]
  have h₁ : Real.exp (2 * a / 3) ≤ 1 + 1.01 * a := by
    linarith only [triangle_exp_linear (k := 2 / 3) (z := 2 * a / 3) ha hu (by linarith only)
        (by norm_num only) le_rfl,
      ha]
  have h₂ : Real.exp (a / 6) ≤ 1 + 0.51 * a := by
    linarith only [triangle_exp_linear (k := 1 / 6) (z := a / 6) ha hu (by linarith only)
        (by norm_num only) (by norm_num only),
      ha]
  have h₃ := mul_le_mul_of_nonneg_left h₁ (div_nonneg ht0 hp.le)
  have h₄ :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (show t ≤ L by linarith only [hl]) hp.le)
      ha
  have h₅ := mul_le_mul_of_nonneg_right (stationary_quadratic ht hl) ha
  have h₆ := mul_le_mul_of_nonneg_left hs (Real.exp_pos (a / 6)).le
  have h₇ :=
    mul_le_mul_of_nonneg_right h₂
      (div_nonneg (show 0 ≤ t ^ 2 / 4 + 1.114441474759 by linarith only [sq_nonneg t]) hp.le)
  have h₈ := Real.add_one_le_exp (a / 6)
  unfold triangleMain triangleLoss
  simp only [div_eq_mul_inv, mul_inv_rev] at h₃ h₄ h₅ h₆ h₇ h₈ ⊢
  linarith only [h₃, h₄, h₅, h₆, h₇, h₈, ha]

/-- For a stationary width, a one-sided triangular explicit-formula estimate
with phase saving r implies the normalized psi bound. Use r = 0 without
phase information. The cutoff correction saves another 7/10000. -/
theorem psi_triangle_of_window (hRH : RiemannHypothesis) (hm : TriangleLogMoments)
    {x t r : ℝ} (ht : 10 ≤ t) (hl : t + 2 ≤ Real.log x)
    (hs : t + 2 * Real.log (3 * t) = Real.log x + 3.423658)
    (hu : triangleScale (Real.log x) t ≤ 0.0066)
    (hw : let a := triangleScale (Real.log x) t
          Summable (triangleZeroWeight a) →
            |Chebyshev.psi x - x| / Real.sqrt x ≤
              t / (2 * Real.pi) * Real.exp (2 * a / 3) +
                Real.exp (a / 6) * (∑' ρ, triangleZeroWeight a ρ) +
                2 / Real.exp (Real.log x / 2) - r) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      triangleMain t + triangleLoss (Real.log x) (triangleScale (Real.log x) t) -
        7 / 10000 - r := by
  have hp : 0 < t := by linarith only [ht]
  have ha : 0 < triangleScale (Real.log x) t :=
    div_pos (mul_pos (by norm_num only) hp)
      (mul_pos (mul_pos two_pos Real.pi_pos) (Real.exp_pos _))
  obtain ⟨hi, hz⟩ := stationary_zero_sum hRH hm hp hs hu
  exact (hw hi).trans (sub_le_sub (stationary_loss ht hl ha.le hu hz) le_rfl)

/-- The stationary equation has a root in [10, L-2] for L ≥ 13.815.
The endpoint signs follow from 3 < log 30 < 3.5. -/
theorem triangle_width_exists {L : ℝ} (hl : 13.815 ≤ L) :
    ∃ t : ℝ, 10 ≤ t ∧ t + 2 ≤ L ∧ t + 2 * Real.log (3 * t) = L + 3.423658 := by
  have hu : Real.log 30 < 3.5 := by
    have he := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num only) (by decide : 7 ≠ 0)
    rw [← Real.exp_natCast_mul] at he
    have h :=
      Real.log_lt_iff_lt_exp (y := (7 : ℕ) * (1 : ℝ)) (show (0 : ℝ) < 30 ^ 2 by norm_num only)
    have hg : Real.log ((30 : ℝ) ^ 2) < (7 : ℕ) * (1 : ℝ) := h.mpr (lt_trans (by norm_num only) he)
    rw [Real.log_pow] at hg
    norm_num only [Nat.cast_ofNat] at hg
    linarith only [hg]
  have hd : 3 < Real.log (3 * (L - 2)) := by
    apply (Real.lt_log_iff_exp_lt (by linarith only [hl])).mpr
    have he := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by decide : 3 ≠ 0)
    rw [← Real.exp_natCast_mul] at he
    norm_num only [Nat.cast_ofNat, mul_one] at he
    linarith only [he, hl]
  have hc : ContinuousOn (fun t : ℝ ↦ t + 2 * Real.log (3 * t)) (Set.Icc 10 (L - 2)) := by
    exact
      continuousOn_id.add
        (continuousOn_const.mul
          ((continuousOn_const.mul continuousOn_id).log fun t h ↦
            (show (0 : ℝ) < 3 * t by linarith only [h.1]).ne'))
  obtain ⟨t, ht, he⟩ :=
    intermediate_value_Icc (by linarith only [hl] : 10 ≤ L - 2) hc
      (show L + 3.423658 ∈ Set.Icc (10 + 2 * Real.log (3 * 10)) (L - 2 + 2 * Real.log (3 * (L - 2)))
        from
        ⟨by
          rw [show (3 : ℝ) * 10 = 30 by norm_num only]
          linarith only [hu, hl], by linarith only [hd]⟩)
  exact ⟨t, ht.1, by linarith only [ht.2], he⟩

/-- A tangent at 6.9 majorizes the required linear growth of the numerator
of the scale. The bound exp(6.9) > 900 uses exp(7) and exp(-0.1). -/
private theorem triangle_scale_le {L t : ℝ} (hl : 13.815 ≤ L) (ht : t + 2 ≤ L) :
    triangleScale L t ≤ 0.0066 := by
  have he := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num only) (by decide : 7 ≠ 0)
  rw [← Real.exp_natCast_mul] at he
  rw [Nat.cast_ofNat, mul_one] at he
  have hb : 900 ≤ Real.exp 6.9 := by
    rw [show (6.9 : ℝ) = 7 + -0.1 by norm_num only, Real.exp_add]
    exact
      le_trans (by norm_num only : (900 : ℝ) ≤ 2.7182818283 ^ 7 * (-0.1 + 1))
        (mul_le_mul he.le (Real.add_one_le_exp _) (by norm_num only) (Real.exp_pos _).le)
  have hc :=
    mul_le_mul hb (Real.add_one_le_exp (L / 2 - 6.9)) (by linarith only [hl]) (Real.exp_pos _).le
  rw [← Real.exp_add, add_sub_cancel] at hc
  unfold triangleScale
  apply (div_le_iff₀ (mul_pos (mul_pos two_pos Real.pi_pos) (Real.exp_pos _))).mpr
  linarith only [hc, hl, ht,
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (Real.exp_pos (L / 2)).le]

/-- For log x ≥ 13.815 only the moment estimates, the explicit-formula window
and the final scalar comparison are needed. The width and its cutoff are
derived internally. The phase credit r can be zero on the high range. -/
theorem psi_triangle_of_comparison (hRH : RiemannHypothesis) (hm : TriangleLogMoments) {x r B : ℝ}
    (hl : 13.815 ≤ Real.log x)
    (hw :
      ∀ t : ℝ,
        10 ≤ t →
          t + 2 ≤ Real.log x →
            let a := triangleScale (Real.log x) t
            a ≤ 0.0066 →
              Summable (triangleZeroWeight a) →
              |Chebyshev.psi x - x| / Real.sqrt x ≤
                t / (2 * Real.pi) * Real.exp (2 * a / 3) +
                    Real.exp (a / 6) * (∑' ρ, triangleZeroWeight a ρ) +
                    2 / Real.exp (Real.log x / 2) -
                  r)
    (hb :
      ∀ t : ℝ,
        10 ≤ t →
          t + 2 ≤ Real.log x →
          t + 2 * Real.log (3 * t) = Real.log x + 3.423658 →
          triangleMain t + triangleLoss (Real.log x) (triangleScale (Real.log x) t) - 7 / 10000 -
              r ≤
            B) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤ B := by
  obtain ⟨t, ht, hu, hs⟩ := triangle_width_exists hl
  have ha := triangle_scale_le hl hu
  exact (psi_triangle_of_window hRH hm ht hu hs ha (hw t ht hu ha)).trans (hb t ht hu hs)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
