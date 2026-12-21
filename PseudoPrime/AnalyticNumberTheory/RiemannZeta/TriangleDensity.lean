/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleAverage

/-! # Normalization and displacement of the triangular density -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The triangular density has mass one and mean one third,
as seen by integrating an arbitrary affine function. -/
private theorem affine_mass (c d : ℝ) :
    (∫ v in (0 : ℝ)..1, 2 * (1 - v) * (c + d * v)) = c + d / 3 := by
  let p := fun v : ℝ ↦ c * (2 * v - v ^ 2) + d * (v ^ 2 - 2 * v ^ 3 / 3)
  have hd (v : ℝ) : HasDerivAt p (2 * (1 - v) * (c + d * v)) v := by
    have h2 := hasDerivAt_pow 2 v
    have h3 := hasDerivAt_pow 3 v
    convert
      ((((hasDerivAt_id' v).const_mul 2).sub h2).const_mul c).add
        ((h2.sub ((h3.const_mul 2).div_const 3)).const_mul d) using
      1
    ring
  have hc : Continuous (fun v : ℝ ↦ 2 * (1 - v) * (c + d * v)) :=
    (continuous_const.mul (continuous_const.sub continuous_id')).mul
      (continuous_const.add (continuous_const.mul continuous_id'))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hd v) (hc.intervalIntegrable _ _)]
  dsimp only [p]
  ring

/-- A tangent to the exponential at the mean bounds the total
tilted mass from below, including negative tilts. -/
theorem triangleD_lower (b : ℝ) : Real.exp (b / 6) ≤ triangleD b := by
  let c := Real.exp (b / 6) * (1 - b / 6)
  let d := Real.exp (b / 6) * (b / 2)
  have hc : Continuous (fun v : ℝ ↦ 2 * (1 - v) * (c + d * v)) :=
    (continuous_const.mul (continuous_const.sub continuous_id')).mul
      (continuous_const.add (continuous_const.mul continuous_id'))
  apply
    le_trans
      (le_of_eq
        (show Real.exp (b / 6) = c + d / 3 by
          dsimp only [c, d]; ring))
  rw [← affine_mass, triangleD]
  apply
    intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
      ((triangle_density_cont b).intervalIntegrable _ _)
  intro v hv
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg two_pos.le (sub_nonneg.mpr hv.2))
  have h :=
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b * v / 2 - b / 6)) (Real.exp_pos (b / 6)).le
  rw [← Real.exp_add, add_sub_cancel] at h
  exact
    le_trans
      (le_of_eq
        (by
          dsimp only [c, d]; ring))
      h

/-- On a symmetric interval the exponential varies by at most
the length times its maximum, by the exponential tangent bound. -/
private theorem exp_gap (u : ℝ) : |Real.exp u - Real.exp (-u)| ≤ 2 * |u| * Real.exp |u| := by
  have h (v : ℝ) : Real.exp v - Real.exp (-v) ≤ 2 * v * Real.exp v := by
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-2 * v)) (Real.exp_pos v).le
    rw [← Real.exp_add, show -2 * v + v = -v by ring] at he
    linarith only [he]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_self hu)))]
    exact h u
  · rw [abs_of_nonpos hu, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith only [hu])))]
    simpa only [neg_neg] using h (-u)

/-- The difference of opposite tilts is bounded by the tilt times
the first moment and the maximum exponential factor. -/
theorem triangleD_gap (b : ℝ) : |triangleD b - triangleD (-b)| ≤ |b| * Real.exp (|b| / 2) / 3 := by
  let d := |b| * Real.exp (|b| / 2)
  have hc : Continuous (fun v : ℝ ↦ 2 * (1 - v) * (0 + d * v)) :=
    (continuous_const.mul (continuous_const.sub continuous_id')).mul
      (continuous_const.add (continuous_const.mul continuous_id'))
  have h := affine_mass 0 d
  rw [zero_add] at h
  unfold triangleD
  rw [←
    intervalIntegral.integral_sub ((triangle_density_cont b).intervalIntegrable _ _)
      ((triangle_density_cont (-b)).intervalIntegrable _ _),
    ← h]
  apply (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
  apply
    intervalIntegral.integral_mono_on zero_le_one
      (((triangle_density_cont b).fun_sub (triangle_density_cont (-b))).abs.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  intro v hv
  have hw := mul_nonneg two_pos.le (sub_nonneg.mpr hv.2)
  rw [triangleDensity, triangleDensity, ← mul_sub, abs_mul, abs_of_nonneg hw, neg_mul, neg_div,
    zero_add]
  apply mul_le_mul_of_nonneg_left _ hw
  apply (exp_gap (b * v / 2)).trans
  rw [abs_div, abs_mul, abs_of_nonneg hv.1, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have he :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg b) hv.2) two_pos.le)
  have hpos := div_nonneg (mul_nonneg (abs_nonneg b) hv.1) two_pos.le
  exact
    (mul_le_mul_of_nonneg_left he (mul_nonneg two_pos.le hpos)).trans_eq
      (by
        dsimp only [d]; ring)

/-- For small tilts the mass absorbs the bounded primitive remainder
together with the logarithmic constant of the explicit formula. -/
private theorem primitive_cost {b x : ℝ} (hb : |b| ≤ 0.0066) (hx : 0 < x) (hbig : 100 ≤ |b| * x) :
    4 - b * x * Real.log (2 * Real.pi) * triangleD (-b) ≤ |b| * x * triangleD (-b) * 2 := by
  have hd : 1 / 2 ≤ triangleD (-b) := by
    linarith only [(abs_le.mp hb).2, Real.add_one_le_exp (-b / 6), triangleD_lower (-b)]
  have hl : |Real.log (2 * Real.pi)| ≤ 1.84 := by
    exact
      abs_le.mpr
        ⟨by linarith only [Analysis.log_two_mul_pi_gt], by
          linarith only [Analysis.log_two_mul_pi_lt]⟩
  have hn : 0 ≤ triangleD (-b) := (half_pos one_pos).le.trans hd
  have h := neg_le_abs (b * x * Real.log (2 * Real.pi) * triangleD (-b))
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hx, abs_of_nonneg hn] at h
  have hp :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (mul_nonneg (abs_nonneg b) hx.le)) hn
  have hm := mul_le_mul hbig hd (half_pos one_pos).le (mul_nonneg (abs_nonneg b) hx.le)
  linarith only [h, hp, hm]

/-- The reciprocal mass is at most the exponential of one sixth of
the absolute width. This bound is valid on either side. -/
theorem triangleD_normalize (b : ℝ) : 1 ≤ triangleD (-b) * Real.exp (|b| / 6) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (triangleD_lower (-b)) (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.one_le_exp_iff]
  linarith only [le_abs_self b]

/-- Normalize a signed triangular estimate for a side chosen by the
error sign. The displacement, phase and constant terms stay separate. -/
theorem triangle_normalize {b x s E Z : ℝ} (hb : |b| ≤ 0.0066) (hx : 0 < x) (hs : 0 < s)
    (hbig : 100 ≤ |b| * x) (he : b * E = |b| * |E|)
    (h :
      b * x * ((E + x + Real.log (2 * Real.pi)) * triangleD (-b) - x * triangleD b + s * Z) ≤ 4) :
    |E| ≤ 2 + Real.exp (|b| / 6) * (x * (|b| * Real.exp (|b| / 2) / 3) + s * |Z|) := by
  have ha : 0 < |b| * x := lt_of_lt_of_le (by norm_num only) hbig
  have hd := (Real.exp_pos _).trans_le (triangleD_lower (-b))
  have hg := le_abs_self (b * (triangleD b - triangleD (-b)))
  rw [abs_mul] at hg
  have hg' := hg.trans (mul_le_mul_of_nonneg_left (triangleD_gap b) (abs_nonneg b))
  have hz := neg_le_abs (b * Z)
  rw [abs_mul] at hz
  have hp : 0 ≤ x * (|b| * Real.exp (|b| / 2) / 3) + s * |Z| :=
    add_nonneg
      (mul_nonneg hx.le
        (div_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (by norm_num only)))
      (mul_nonneg hs.le (abs_nonneg _))
  have hn := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hp (triangleD_normalize b)) ha.le
  apply le_of_mul_le_mul_left _ (mul_pos ha hd)
  linarith only [h, primitive_cost hb hx hbig, hn, congrArg (fun u ↦ u * x * triangleD (-b)) he,
    mul_le_mul_of_nonneg_left hg' (mul_pos hx hx).le,
    mul_le_mul_of_nonneg_left hz (mul_pos hx hs).le]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
