/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import PseudoPrime.Analysis.SecondDerivativeInterpolation
public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorPsiLower

/-! # Scalar gap for the variable-width finite Chebyshev comparison -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The difference between the finite Chebyshev lower estimate and the
principal upper estimate at L = r/s and threshold J. -/
@[expose]
public noncomputable def interiorWidthGap (a η s J A B r : ℝ) : ℝ :=
  interiorWidthPsiLower a η r - (4 * a - 2 * Real.log r) * r / s -
    (A * (r + r⁻¹) + B * (Real.sqrt r + (Real.sqrt r)⁻¹) + (2 * (A + B))) / J

/-- Slope of the variable-width gap for a positive radius. -/
@[expose]
public noncomputable def interiorWidthSlope (a η s J A B r : ℝ) : ℝ :=
  (12 * a + 4 - 4 * a / s) + (2 / s - 8) * (Real.log r + 1) +
      (2 * Real.sqrt 17 - η * (6 * a - 2 + Real.log 17 - 6 * Real.log r)) / r -
    (A * (1 - (r ^ 2)⁻¹) + (B / 2) * ((Real.sqrt r)⁻¹ - (Real.sqrt r ^ 3)⁻¹)) / J

/-- At positive radius, differentiating the gap gives the explicit slope. -/
public theorem interior_width_gap_deriv {a η s J A B r : ℝ} (hr : 0 < r) (hs' : s ≠ 0)
    (hJ : J ≠ 0) :
    HasDerivAt (interiorWidthGap a η s J A B) (interiorWidthSlope a η s J A B r) r := by
  have hl := Real.hasDerivAt_log hr.ne'
  have hs := Real.hasDerivAt_sqrt hr.ne'
  have hs0 := (Real.sqrt_pos.2 hr).ne'
  have h₁ := (hasDerivAt_const r (12 * a + 4)).sub (hl.const_mul 8)
  have h₂ := ((hasDerivAt_const r (3 * a + 2)).sub hl).sub_const (Real.log 17 / 2)
  have h₃ :=
    (((hl.const_mul (6 * a - 2)).sub ((hl.pow 2).const_mul 3)).add
          (hl.mul_const (Real.log 17))).const_add
      (6 * a - (3 * a + 1) * Real.log 17 + Real.log 17 ^ 2 / 4)
  have hmain :=
    ((h₁.mul (hasDerivAt_id r)).sub (h₂.const_mul (2 * Real.sqrt 17))).sub (h₃.const_mul η)
  have hcon :=
    (((hasDerivAt_const r (4 * a)).sub (hl.const_mul 2)).mul (hasDerivAt_id r)).div_const s
  have hcost :=
    ((((hasDerivAt_id r).add ((hasDerivAt_id r).inv hr.ne')).const_mul A).add
          ((hs.add (hs.inv hs0)).const_mul B)).add_const
      (2 * (A + B))
  have h := (hmain.sub hcon).sub (hcost.div_const J)
  convert h using 1
  · funext x
    simp only [interiorWidthGap, interiorWidthPsiLower, Pi.sub_apply, Pi.add_apply, Pi.pow_apply,
      Pi.mul_apply, Pi.inv_apply, id_eq]
    ring
  · norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.sub_apply, id_eq]
    unfold interiorWidthSlope
    simp only [zero_sub, neg_mul, mul_assoc, inv_mul_cancel₀ hr.ne']
    apply mul_right_cancel₀ (mul_ne_zero hs' hJ)
    simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
    ring

/-- The second derivative multiplied by the square of the radius.
This normalization preserves the sign at positive radii. -/
@[expose]
public noncomputable def interiorWidthCurvature (a η s J A B r : ℝ) : ℝ :=
  (2 / s - 8) * r + η * (6 * a + 4 + Real.log 17 - 6 * Real.log r) - 2 * Real.sqrt 17 -
        2 * A / (J * r) +
      B * Real.sqrt r / (4 * J) -
    3 * B / (4 * J * Real.sqrt r)

/-- The explicit curvature is the derivative of the slope, scaled by `r²`. -/
public theorem interior_width_slope_deriv {a η s J A B r : ℝ} (hr : 0 < r) (hs' : s ≠ 0)
    (hJ : J ≠ 0) :
    HasDerivAt (interiorWidthSlope a η s J A B) (interiorWidthCurvature a η s J A B r / r ^ 2)
      r := by
  have hl := Real.hasDerivAt_log hr.ne'
  have hs := Real.hasDerivAt_sqrt hr.ne'
  have hi := hasDerivAt_id r
  have hs0 := (Real.sqrt_pos.mpr hr).ne'
  have h₁ := ((hl.add_const 1).const_mul (2 / s - 8)).const_add (12 * a + 4 - 4 * a / s)
  have h₂ :=
    ((((hl.const_mul 6).sub_const (6 * a - 2 + Real.log 17)).const_mul η).const_add
          (2 * Real.sqrt 17)).div
      hi hr.ne'
  have h₃ := (((hi.pow 2).inv (pow_ne_zero 2 hr.ne')).const_sub 1).const_mul A
  have h₄ := ((hs.inv hs0).sub ((hs.pow 3).inv (pow_ne_zero 3 hs0))).const_mul (B / 2)
  have h := (h₁.add h₂).sub ((h₃.add h₄).div_const J)
  convert h using 1
  · funext x
    simp only [interiorWidthSlope, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.div_apply,
      Pi.inv_apply, id_eq]
    ring
  · unfold interiorWidthCurvature
    simp only [pow_one, Nat.cast_ofNat, Nat.reduceSub, Pi.pow_apply, id_eq]
    have hs2 := Real.sq_sqrt hr.le
    generalize Real.sqrt r = t at *
    rw [← hs2]
    have h := inv_mul_cancel₀ hs0
    have h2 := inv_mul_cancel₀ (pow_ne_zero 2 hs0)
    rw [← inv_pow] at h2
    apply mul_right_cancel₀ (mul_ne_zero hs' hJ)
    simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
    linear_combination
      (s * J) *
          ((2 * s⁻¹ - 8) * t⁻¹ ^ 2 - η * 6 * t⁻¹ ^ 4 + 2 * A * J⁻¹ * t⁻¹ ^ 6 +
            3 / 4 * B * J⁻¹ * t⁻¹ ^ 5) *
          h2 +
        (s * J) * (B * J⁻¹ * t⁻¹ ^ 3 / 4) * h

/-- One-sided radius, logarithm and square-root bounds give an upper bound
on the scaled curvature by discarding the two nonpositive cost terms. -/
public theorem interior_width_curvature_le {a η s J A B r l z w q t : ℝ} (hr : 0 < r) (hJ : 0 < J)
    (hη : 0 ≤ η) (hA : 0 ≤ A) (hB : 0 ≤ B) (hβ : 2 / s - 8 ≤ 0) (hl : l ≤ r) (hz : z ≤ Real.log r)
    (hw : Real.log 17 ≤ w) (hq : q ≤ Real.sqrt 17) (ht : Real.sqrt r ≤ t) :
    interiorWidthCurvature a η s J A B r ≤
      (2 / s - 8) * l + η * (6 * a + 4 + w - 6 * z) - 2 * q + B * t / (4 * J) := by
  have hl' := mul_le_mul_of_nonpos_left hl hβ
  have hz' : 6 * a + 4 + Real.log 17 - 6 * Real.log r ≤ 6 * a + 4 + w - 6 * z := by
    linarith only [hz, hw]
  have hm := mul_le_mul_of_nonneg_left hz' hη
  have hb :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hB)
      (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 4) hJ.le)
  have hA' := div_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 2) hA) (mul_nonneg hJ.le hr.le)
  have hB' :=
    div_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 3) hB)
      (mul_nonneg (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 4) hJ.le) (Real.sqrt_nonneg r))
  dsimp only [interiorWidthCurvature]
  linarith only [hl', hm, hq, hb, hA', hB']

/-- A nonpositive endpoint-based curvature cap and positive gaps at both
endpoints certify positivity throughout a positive radius cell. -/
public theorem interior_width_gap_pos {a η s J A B l u z w q t r : ℝ} (hl : 0 < l) (hlu : l < u)
    (hs : s ≠ 0) (hJ : 0 < J) (hη : 0 ≤ η) (hA : 0 ≤ A) (hB : 0 ≤ B) (hβ : 2 / s - 8 ≤ 0)
    (hz : z ≤ Real.log l) (hw : Real.log 17 ≤ w) (hq : q ≤ Real.sqrt 17) (ht : Real.sqrt u ≤ t)
    (hc : (2 / s - 8) * l + η * (6 * a + 4 + w - 6 * z) - 2 * q + B * t / (4 * J) ≤ 0)
    (hleft : 0 < interiorWidthGap a η s J A B l) (hright : 0 < interiorWidthGap a η s J A B u)
    (hr : r ∈ Set.Icc l u) : 0 < interiorWidthGap a η s J A B r := by
  have hpos {x : ℝ} (hx : x ∈ Set.Icc l u) : 0 < x := hl.trans_le hx.1
  have hbound {x : ℝ} (hx : x ∈ Set.Icc l u) : interiorWidthCurvature a η s J A B x / x ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      ((interior_width_curvature_le (hpos hx) hJ hη hA hB hβ hx.1
            (hz.trans (Real.log_le_log hl hx.1)) hw hq ((Real.sqrt_le_sqrt hx.2).trans ht)).trans
        hc)
      (sq_nonneg x)
  have h :=
    Analysis.lower_bound_on_interval_of_second_deriv_le hlu (le_refl (0 : ℝ))
      (fun _ hx ↦ interior_width_gap_deriv (hpos hx) hs hJ.ne')
      (fun _ hx ↦ interior_width_slope_deriv (hpos hx) hs hJ.ne') (fun _ hx ↦ hbound hx)
      (min_le_left _ _) (min_le_right _ _) hr
  simp only [zero_mul, zero_div, sub_zero] at h
  exact (lt_min hleft hright).trans_le h

/-- A nonpositive endpoint-based curvature cap and positive gaps at both
endpoints certify positivity with a logarithmic contribution throughout the radius cell. -/
public theorem interior_width_credit_pos {a η s J A B l u z w q t r α β : ℝ} (hl : 0 < l)
    (hlu : l < u) (hs : s ≠ 0) (hJ : 0 < J) (hη : 0 ≤ η) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hβ : 2 / s - 8 ≤ 0) (hz : z ≤ Real.log l) (hw : Real.log 17 ≤ w) (hq : q ≤ Real.sqrt 17)
    (ht : Real.sqrt u ≤ t)
    (hc : (2 / s - 8) * l + η * (6 * a + 4 + w - 6 * z) - 2 * q + B * t / (4 * J) + 2 * α ≤ 0)
    (hleft : 0 < interiorWidthGap a η s J A B l + (α * (6 * a - 2 * Real.log l) + β))
    (hright : 0 < interiorWidthGap a η s J A B u + (α * (6 * a - 2 * Real.log u) + β))
    (hr : r ∈ Set.Icc l u) :
    0 < interiorWidthGap a η s J A B r + (α * (6 * a - 2 * Real.log r) + β) := by
  have hpos {x : ℝ} (hx : x ∈ Set.Icc l u) : 0 < x := hl.trans_le hx.1
  have h₁ (x : ℝ) (hx : x ∈ Set.Icc l u) :=
    (((Real.hasDerivAt_log (hpos hx).ne').const_mul 2).const_sub (6 * a)).const_mul α |>.add_const β
  have h₂ (x : ℝ) (hx : x ∈ Set.Icc l u) :
    HasDerivAt (fun y : ℝ ↦ α * -(2 * y⁻¹)) ((2 * α) / x ^ 2) x := by
    convert (((hasDerivAt_inv (hpos hx).ne').const_mul 2).neg.const_mul α) using 1
    ring
  have hbound (x : ℝ) (hx : x ∈ Set.Icc l u) :
    interiorWidthCurvature a η s J A B x / x ^ 2 + (2 * α) / x ^ 2 ≤ 0 := by
    rw [← add_div]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg x)
    have hb :=
      interior_width_curvature_le (a := a) (hpos hx) hJ hη hA hB hβ hx.1
        (hz.trans (Real.log_le_log hl hx.1)) hw hq ((Real.sqrt_le_sqrt hx.2).trans ht)
    linarith only [hb, hc]
  have h :=
    Analysis.lower_bound_on_interval_of_second_deriv_le hlu (le_refl (0 : ℝ))
      (fun x hx ↦ (interior_width_gap_deriv (hpos hx) hs hJ.ne').add (h₁ x hx))
      (fun x hx ↦ (interior_width_slope_deriv (hpos hx) hs hJ.ne').add (h₂ x hx)) hbound
      (min_le_left _ _) (min_le_right _ _) hr
  simp only [zero_mul, zero_div, sub_zero] at h
  exact (lt_min hleft hright).trans_le h

/-- Rational enclosures for log and square root suffice to give a
lower bound on an endpoint gap. Bound each signed term before subtracting the costs. -/
public theorem interior_width_endpoint_gt {a A B η s J r zl zu wl wu q tlo thi threshold : ℝ}
    (hη : 0 ≤ η) (hJ : 0 < J) (hwidth : 0 ≤ 6 * a - 2) (hcostB : 0 ≤ B) (ha : 0 < r)
    (hB : 2 / s - 8 ≤ 0) (hz0 : 0 ≤ zl) (hzl : zl ≤ Real.log r) (hzu : Real.log r ≤ zu)
    (hw0 : 0 ≤ wl) (hwl : wl ≤ Real.log 17) (hwu : Real.log 17 ≤ wu) (hq : Real.sqrt 17 ≤ q)
    (ht0 : 0 < tlo) (htl : tlo ≤ Real.sqrt r) (htu : Real.sqrt r ≤ thi)
    (htail : 0 ≤ 3 * a + 2 - zl - wl / 2)
    (h :
      ((12 * a + 4 - 4 * a / s) + (2 / s - 8) * zu) * r - 2 * q * (3 * a + 2 - zl - wl / 2) -
          η * (6 * a + (6 * a - 2) * zu - 3 * zl ^ 2 - (3 * a + 1) * wl + zu * wu + wu ^ 2 / 4) -
          (A * (r + r⁻¹) + B * (thi + tlo⁻¹) + 2 * (A + B)) / J >
        threshold) :
    threshold < interiorWidthGap a η s J A B r := by
  have hz : 0 ≤ Real.log r := hz0.trans hzl
  have hw : 0 ≤ Real.log 17 := hw0.trans hwl
  have hlin := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hzu hB) ha.le
  have hdiff : 3 * a + 2 - Real.log r - Real.log 17 / 2 ≤ 3 * a + 2 - zl - wl / 2 := by
    linarith only [hzl, hwl]
  have hroot :=
    (mul_le_mul_of_nonneg_left hdiff (Real.sqrt_nonneg 17)).trans
      (mul_le_mul_of_nonneg_right hq htail)
  have hmix := mul_le_mul hzu hwu hw (hz.trans hzu)
  have hzs := pow_le_pow_left₀ hz0 hzl 2
  have hws := pow_le_pow_left₀ hw hwu 2
  have hpoly :
    6 * a + (6 * a - 2) * Real.log r - 3 * Real.log r ^ 2 - (3 * a + 1) * Real.log 17 +
        Real.log r * Real.log 17 +
        Real.log 17 ^ 2 / 4 ≤
      6 * a + (6 * a - 2) * zu - 3 * zl ^ 2 - (3 * a + 1) * wl + zu * wu + wu ^ 2 / 4 := by
    have hc : 0 ≤ 3 * a + 1 := by linarith only [hwidth]
    have hu := mul_le_mul_of_nonneg_left hzu hwidth
    have hl := mul_le_mul_of_nonneg_left hwl hc
    linarith only [hu, hzs, hl, hmix, hws]
  have hc :
    A * (r + r⁻¹) + B * (Real.sqrt r + (Real.sqrt r)⁻¹) + 2 * (A + B) ≤
      A * (r + r⁻¹) + B * (thi + tlo⁻¹) + 2 * (A + B) := by
    have ht := add_le_add htu (inv_anti₀ ht0 htl)
    linarith only [mul_le_mul_of_nonneg_left ht hcostB]
  unfold interiorWidthGap interiorWidthPsiLower
  have hp := mul_le_mul_of_nonneg_left hpoly hη
  have hcost := div_le_div_of_nonneg_right hc hJ.le
  simp only [div_eq_mul_inv] at h hlin hroot hp hcost ⊢
  nlinarith only [h, hlin, hroot, hp, hcost]

/-- Rational enclosures for log and square root suffice to certify the
left-endpoint gap. Bound each signed term before subtracting the costs. -/
public theorem interior_width_endpoint_pos {a A B η s J r zl zu wl wu q tlo thi : ℝ} (hη : 0 ≤ η)
    (hJ : 0 < J) (hwidth : 0 ≤ 6 * a - 2) (hcostB : 0 ≤ B) (ha : 0 < r) (hB : 2 / s - 8 ≤ 0)
    (hz0 : 0 ≤ zl) (hzl : zl ≤ Real.log r) (hzu : Real.log r ≤ zu) (hw0 : 0 ≤ wl)
    (hwl : wl ≤ Real.log 17) (hwu : Real.log 17 ≤ wu) (hq : Real.sqrt 17 ≤ q) (ht0 : 0 < tlo)
    (htl : tlo ≤ Real.sqrt r) (htu : Real.sqrt r ≤ thi) (htail : 0 ≤ 3 * a + 2 - zl - wl / 2)
    (h :
      ((12 * a + 4 - 4 * a / s) + (2 / s - 8) * zu) * r - 2 * q * (3 * a + 2 - zl - wl / 2) -
          η * (6 * a + (6 * a - 2) * zu - 3 * zl ^ 2 - (3 * a + 1) * wl + zu * wu + wu ^ 2 / 4) -
          (A * (r + r⁻¹) + B * (thi + tlo⁻¹) + 2 * (A + B)) / J >
        0) :
    0 < interiorWidthGap a η s J A B r := by
  exact
    interior_width_endpoint_gt hη hJ hwidth hcostB ha hB hz0 hzl hzu hw0 hwl hwu hq ht0 htl htu
      htail h

end PseudoPrime.PrimeTestBounds.MillerRabin
