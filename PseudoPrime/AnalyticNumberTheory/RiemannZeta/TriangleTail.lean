/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleOrigin
import PseudoPrime.Analysis.LogTaylorBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

/-! # Oscillatory tail of the triangular moments -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Reduce the endpoint modulo three turns and use the complementary
angle to obtain the signs and magnitudes in the boundary correction. -/
private theorem trig_twenty : 0.4 ≤ Real.cos 20 ∧ 0.9 ≤ Real.sin 20 := by
  let d := 13 * Real.pi / 2 - 20
  have hl : 0.419 ≤ d := by
    dsimp only [d]
    linarith only [Real.pi_gt_d4]
  have hu : d ≤ 0.421 := by
    dsimp only [d]
    linarith only [Real.pi_lt_d4]
  have hp : 0 < d := by linarith only [hl]
  have he : (20 : ℝ) = Real.pi / 2 - d + (3 : ℕ) * (2 * Real.pi) := by
    dsimp only [d]
    norm_num only [Nat.cast_ofNat]
    ring
  rw [he, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_pi_div_two_sub,
    Real.sin_pi_div_two_sub]
  constructor
  · linarith only [Real.sin_gt_sub_cube hp, hl, pow_le_pow_left₀ hp.le hu 3]
  · linarith only [Real.one_sub_sq_div_two_le_cos (x := d), pow_le_pow_left₀ hp.le hu 2]

/-- A positive majorant for the Fourier numerator retains the signed
sine oscillation. The error is at most 40/(19t) from height 20. -/
private theorem numerator_majorant {t : ℝ} (ht : 20 ≤ t) :
    (t - Real.sin t) ^ 2 + (1 - Real.cos t) ^ 2 ≤ (t - Real.sin t + 40 / 19 * t⁻¹) ^ 2 := by
  have hp : 0 < t := by linarith only [ht]
  have h : 19 / 20 * t ≤ t - Real.sin t := by linarith only [ht, Real.sin_le_one t]
  have hm := mul_le_mul_of_nonneg_right h (inv_pos.mpr hp).le
  rw [mul_assoc, mul_inv_cancel₀ hp.ne'] at hm
  have hc :=
    pow_le_pow_left₀ (sub_nonneg.mpr (Real.cos_le_one t))
      (show 1 - Real.cos t ≤ 2 by linarith only [Real.neg_one_le_cos t]) 2
  linarith only [hm, hc, sq_nonneg t⁻¹]

/-- Divide the signed numerator majorant by t² and include the
factor 1/t common to the two integrands. -/
private theorem modulus_tail_bound {t : ℝ} (ht : 20 ≤ t) :
    Analysis.triangleModulus t * t⁻¹ ≤
      2 * t⁻¹ ^ 2 - 2 * Real.sin t * t⁻¹ ^ 3 + 80 / 19 * t⁻¹ ^ 4 := by
  have hp : 0 < t := by linarith only [ht]
  have hs : Analysis.triangleModulus t ≤ 2 * (t - Real.sin t + 40 / 19 * t⁻¹) / t ^ 2 := by
    have hn : 0 ≤ 2 * (t - Real.sin t + 40 / 19 * t⁻¹) / t ^ 2 := by
      apply div_nonneg _ (sq_nonneg _)
      linarith only [ht, Real.sin_le_one t, inv_pos.mpr hp]
    apply le_of_sq_le_sq _ hn
    rw [Analysis.triangleModulus_sq hp, div_pow, ← pow_mul, show 2 * 2 = 4 by rfl]
    apply div_le_div_of_nonneg_right _ (pow_pos hp 4).le
    linarith only [numerator_majorant ht]
  apply (mul_le_mul_of_nonneg_right hs (inv_pos.mpr hp).le).trans_eq
  have h := congrArg (fun z : ℝ ↦ z * t⁻¹ ^ 2) (mul_inv_cancel₀ hp.ne')
  simp only [div_eq_mul_inv, ← inv_pow]
  linarith only [h]

/-- Primitive majorizing the tail with weight w(t) = b + d log t.
The last two terms implement two integrations by parts simultaneously. -/
private noncomputable def tailPrimitive (w : ℝ → ℝ) (d t : ℝ) : ℝ :=
  -2 * (w t + d) * t⁻¹ - 80 / 57 * (w t + d / 3) * t⁻¹ ^ 3 + 2 * w t * t⁻¹ ^ 3 * Real.cos t -
    2 * (d - 3 * w t) * t⁻¹ ^ 4 * (Real.sin t - 1)

/-- Differentiation leaves a nonnegative correction proportional to
(12w - 7d)(1 - sin t), so the signed sine term stays in the bound. -/
private theorem tail_deriv {w : ℝ → ℝ} {d t : ℝ} (hp : 0 < t) (hw : HasDerivAt w (d * t⁻¹) t) :
    HasDerivAt (tailPrimitive w d)
      ((2 * t⁻¹ ^ 2 - 2 * Real.sin t * t⁻¹ ^ 3 + 80 / 19 * t⁻¹ ^ 4) * w t +
        2 * (12 * w t - 7 * d) * t⁻¹ ^ 5 * (1 - Real.sin t))
      t := by
  have hi : HasDerivAt (fun u : ℝ ↦ u⁻¹) (-(t⁻¹ ^ 2)) t := by
    simpa only [inv_pow] using hasDerivAt_inv hp.ne'
  have ha := ((hw.add_const d).const_mul (-2)).mul hi
  have hb := ((hw.add_const (d / 3)).const_mul (80 / 57)).mul (hi.pow 3)
  have hc := (((hw.const_mul 2).mul (hi.pow 3)).mul (Real.hasDerivAt_cos t))
  have he :=
    (((((hw.const_mul 3).const_sub d).const_mul 2).mul (hi.pow 4)).mul
      ((Real.hasDerivAt_sin t).sub_const 1))
  convert (((ha.sub hb).add hc).sub he) using 1
  · rfl
  norm_num only [Nat.cast_ofNat, Pi.mul_apply, Pi.pow_apply]
  ring

/-- The primitive is nonpositive on the tail. The cosine term is
dominated by the leading negative term, and both remainders have sign. -/
private theorem tail_nonpos {w : ℝ → ℝ} {d t : ℝ} (ht : 20 ≤ t) (hd : 0 ≤ d) (hw : d ≤ w t) :
    tailPrimitive w d t ≤ 0 := by
  have hp : 0 < t := by linarith only [ht]
  have hi := (inv_pos.mpr hp).le
  have hu : t⁻¹ ^ 3 ≤ t⁻¹ := by
    have he := inv_le_one_of_one_le₀ (show 1 ≤ t by linarith only [ht])
    exact pow_le_of_le_one hi he (by decide : 3 ≠ 0)
  have hc := mul_le_of_le_one_right (mul_nonneg (hd.trans hw) (pow_nonneg hi 3)) (Real.cos_le_one t)
  have hs :=
    mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (show d - 3 * w t ≤ 0 by linarith only [hd, hw])
        (pow_nonneg hi 4))
      (sub_nonpos.mpr (Real.sin_le_one t))
  unfold tailPrimitive
  linarith only [hc, hs, mul_le_mul_of_nonneg_left hu (hd.trans hw), mul_nonneg hd hi,
    mul_nonneg (hd.trans hw) (pow_nonneg hi 3), mul_nonneg hd (pow_nonneg hi 3)]

/-- The boundary terms at twenty reduce the tail estimate by at
least 0.00009625 times the weight there. -/
private theorem tail_boundary {w : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d) (hw : d ≤ w 20) :
    -tailPrimitive w d 20 ≤
      (w 20 + d) / 10 + 4 / (3 * 400 * 19) * (w 20 + d / 3) - 0.00009625 * w 20 := by
  have hc := mul_le_mul_of_nonneg_left trig_twenty.1 (hd.trans hw)
  have hs :=
    mul_le_mul_of_nonneg_left trig_twenty.2 (show 0 ≤ 3 * w 20 - d by linarith only [hd, hw])
  unfold tailPrimitive
  linarith only [hc, hs, hd]

/-- Integrate the derivative comparison on compact subintervals and
pass to infinity. No estimate on the phase at the moving endpoint is needed. -/
private theorem weighted_tail {w : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d) (hw : ∀ t : ℝ, 20 ≤ t → d ≤ w t)
    (hdw : ∀ t : ℝ, 20 ≤ t → HasDerivAt w (d * t⁻¹) t)
    (hi : MeasureTheory.IntegrableOn (triangleIntegrand (fun t ↦ w t / t)) (Set.Ioi 0)) :
    (∫ t in Set.Ioi (20 : ℝ), Analysis.triangleModulus t * (w t / t)) ≤
      (w 20 + d) / 10 + 4 / (3 * 400 * 19) * (w 20 + d / 3) - 0.00009625 * w 20 := by
  have hj :
    MeasureTheory.IntegrableOn (fun t ↦ Analysis.triangleModulus t * (w t / t))
      (Set.Ioi (1 : ℝ)) := by
    apply (hi.mono_set (Set.Ioi_subset_Ioi zero_le_one)).congr_fun_ae
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    exact ite_eq_left (show 1 < t from ht)
  have hm := hj.mono_set (Set.Ioi_subset_Ioi (by norm_num only : (1 : ℝ) ≤ 20))
  apply
    le_of_tendsto
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 20 hm
        (Filter.tendsto_id : Filter.Tendsto (fun x : ℝ ↦ x) Filter.atTop Filter.atTop))
  filter_upwards [Filter.eventually_ge_atTop (20 : ℝ)] with b hb
  have hp (x : ℝ) (hx : 20 ≤ x) : 0 < x := by linarith only [hx]
  have he (x : ℝ) (hx : 20 ≤ x) := tail_deriv (hp x hx) (hdw x hx)
  apply
    le_trans _
      (sub_le_iff_le_add.mpr
        (by linarith only [tail_nonpos hb hd (hw b hb), tail_boundary hd (hw 20 le_rfl)] :
          tailPrimitive w d b ≤
            (w 20 + d) / 10 + 4 / (3 * 400 * 19) * (w 20 + d / 3) - 0.00009625 * w 20 +
              tailPrimitive w d 20))
  apply
    intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hb
      (fun x hx ↦ (he x hx.1).continuousAt.continuousWithinAt)
      (fun x hx ↦ (he x hx.1.le).hasDerivWithinAt)
      (hj.mono_set (fun _ hx ↦ lt_of_lt_of_le (by norm_num only : (1 : ℝ) < 20) hx.1))
  intro x hx
  have ha := hw x hx.1.le
  have hc :=
    mul_nonneg
      (mul_nonneg (show 0 ≤ 2 * (12 * w x - 7 * d) by linarith only [hd, ha])
        (pow_nonneg (inv_pos.mpr (hp x hx.1.le)).le 5))
      (sub_nonneg.mpr (Real.sin_le_one x))
  rw [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_right (modulus_tail_bound hx.1.le) (hd.trans ha), hc]

/-- Both triangular tail estimates, with the oscillatory correction.
Use the constant weight and then the natural logarithm. -/
theorem triangle_tail : TriangleTail := by
  have he :=
    Analysis.rationalLogIntervalCheck_sound (N := 20) (j := 4) (n := 16) (lo := 2) (hi :=
      2996 / 1000) (by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div] at he
  constructor
  · have h :=
      weighted_tail (w := fun _ ↦ 1) (d := 0) le_rfl (fun _ _ ↦ zero_le_one)
        (fun t _ ↦ by
          rw [zero_mul]; exact hasDerivAt_const t 1)
        triangle_log_integrable
    linarith only [h]
  · have hw (t : ℝ) (ht : 20 ≤ t) : 1 ≤ Real.log t :=
      le_trans (by linarith only [he.1] : 1 ≤ Real.log 20) (Real.log_le_log (by norm_num only) ht)
    have hd (t : ℝ) (ht : 20 ≤ t) : HasDerivAt Real.log (1 * t⁻¹) t := by
      rw [one_mul]
      exact Real.hasDerivAt_log (by linarith only [ht])
    have h := weighted_tail zero_le_one hw hd triangle_log_sq_integrable
    linarith only [h, he.1, he.2]

/-- The only remaining numerical integral estimates are the two compact
middle bounds. The small and infinite intervals have been discharged. -/
theorem triangle_moments_of_middle (hm : TriangleMiddle) : TriangleLogMoments := by
  exact triangle_moments_of_parts hm triangle_tail

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
