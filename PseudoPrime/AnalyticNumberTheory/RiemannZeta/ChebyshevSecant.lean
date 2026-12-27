/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevExcess
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two-sided bounds for integrated secants of the Chebyshev error -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The square-coordinate primitive is integrable on any positively
oriented compact interval with positive left endpoint. Translate that
interval below when comparing two ways of averaging a difference. -/
private theorem psi_primitive_interval {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    IntervalIntegrable psiSquarePrimitive MeasureTheory.volume p q := by
  exact ContinuousOn.intervalIntegrable_of_Icc hpq (psiSquarePrimitive_continuousOn hp q)

/-- Integrate the primitive evaluated at a translate of the variable
when the translated segment has positive left endpoint. Continuity
allows splitting both differences in the rectangle identity. -/
private theorem psi_primitive_shift {p q v : ℝ} (hp : 0 < v + p) (hpq : p ≤ q) :
    IntervalIntegrable (fun t => psiSquarePrimitive (v + t)) MeasureTheory.volume p q := by
  apply ContinuousOn.intervalIntegrable_of_Icc hpq
  refine
    (psiSquarePrimitive_continuousOn hp (v + q)).comp
      (continuous_const.add continuous_id').continuousOn ?_
  exact fun _ ht => ⟨add_le_add_right ht.1 v, add_le_add_right ht.2 v⟩

/-- For a positive length h and positive p at most q, the integral
of the h-secants equals the average of primitive differences over
the two translated endpoints. Add adjacent intervals so that no
order between q and p plus h is required. -/
theorem psiSquareSecant_integral {p q h : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hh : 0 < h) :
    (∫ v in p..q, psiSquareSecant h v) =
      (∫ t in (0 : ℝ)..h, psiSquarePrimitive (q + t) - psiSquarePrimitive (p + t)) / h := by
  have hq := hp.trans_le hpq
  have hi := psi_primitive_interval hp hpq
  have hv := psi_primitive_shift (add_pos hh hp) hpq
  have hs := psi_primitive_shift (show 0 < p + 0 by simpa only [add_zero] using hp) hh.le
  have ht := psi_primitive_shift (show 0 < q + 0 by simpa only [add_zero] using hq) hh.le
  simp only [psiSquareSecant, add_comm _ h, intervalIntegral.integral_div,
    intervalIntegral.integral_sub hv hi, intervalIntegral.integral_sub ht hs,
    intervalIntegral.integral_comp_add_left, add_zero]
  have h₁ :=
    intervalIntegral.integral_add_adjacent_intervals hi
      (psi_primitive_interval hq (le_add_of_nonneg_right hh.le))
  have h₂ :=
    intervalIntegral.integral_add_adjacent_intervals
      (psi_primitive_interval hp (le_add_of_nonneg_right hh.le))
      (psi_primitive_interval (add_pos hp hh) (add_le_add_left hpq h))
  apply congrArg (fun z : ℝ => z / h)
  rw [add_comm h p, add_comm h q]
  linarith only [h₁, h₂]

/-- For a sign k the signed height is at most its absolute value.
The two choices will handle both directions of the error. -/
private theorem psi_sign_le {k : ℝ} (hk : k = 1 ∨ k = -1) (y : ℝ) : k * y ≤ |y| := by
  rcases hk with rfl | rfl
  · rw [one_mul]
    exact le_abs_self y
  rw [neg_one_mul]
  exact neg_le_abs y

/-- On a positive interval the integral of either signed secant
minus the threshold is at most the positive excess integral.
This uses the full interval, including secants that cross a jump. -/
theorem psiSquareSecant_le_excess {p q h k : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hh : 0 < h)
    (hk : k = 1 ∨ k = -1) (B : ℝ) :
    k * (∫ v in p..q, psiSquareSecant h v) - (q - p) * B ≤ psiSquareExcess p q h B := by
  have hi := (psiSquareSecant_continuousOn hp hh q).const_mul k
  have hj := hi.intervalIntegrable_of_Icc hpq (μ := MeasureTheory.volume)
  have he :=
    MeasureTheory.setIntegral_mono_on (hi.sub (continuousOn_const (c := B))).integrableOn_Icc
      (psiSquareExcess_integrable hp hh q B) measurableSet_Icc
      (fun v _ =>
        (sub_le_sub (psi_sign_le hk (psiSquareSecant h v)) (le_refl B)).trans (le_max_left _ _))
  simp only [Pi.sub_apply] at he
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpq,
    intervalIntegral.integral_sub hj intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at he
  exact he

/-- On any positive interval where the signed slope has an affine
lower bound, the signed primitive difference dominates its midpoint
value times the length. Negate the sign to apply the upper comparison. -/
private theorem psi_segment_affine {p q k C D : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (h : ∀ t ∈ Set.Icc p q, C + D * t ≤ k * psiSquareSlope t) :
    (q - p) * (C + D * (p + q) / 2) ≤ k * (psiSquarePrimitive q - psiSquarePrimitive p) := by
  rcases hpq.eq_or_lt with rfl | hlt
  · rw [sub_self, sub_self, zero_mul, mul_zero]
  have hh := sub_pos.mpr hlt
  have he : p + (q - p) = q := by ring
  have hf :=
    psiSquareSecant_le_affine hp hh (k := -k) (C := -C) (D := -D)
      (by
        rw [he]
        intro t ht
        linarith only [h t ht])
  rw [psiSquareSecant, he, ← mul_div_assoc, div_le_iff₀ hh] at hf
  linarith only [hf]

/-- If the interval lies to the left of the peak w, a slope bounded
below by the left affine side of height M loses at most a triangle
based at p. Dropping the nonnegative end correction also covers q = w. -/
private theorem psi_segment_left {p q k M w c : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hc : 0 ≤ c)
    (h : ∀ t ∈ Set.Icc p q, M - c * (w - t) ≤ k * psiSquareSlope t) :
    M * (q - p) - c / 2 * (p - w) ^ 2 ≤ k * (psiSquarePrimitive q - psiSquarePrimitive p) := by
  have hf :=
    psi_segment_affine hp hpq (k := k) (C := M - c * w) (D := c)
      (fun _ ht => by linarith only [h _ ht])
  linarith only [hf, mul_nonneg hc (sq_nonneg (q - w))]

/-- For the right affine side, drop the nonnegative correction at
the starting point. The loss depends only on the squared distance
from the endpoint q to the peak w. -/
private theorem psi_segment_right {p q k M w d : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hd : 0 ≤ d)
    (h : ∀ t ∈ Set.Icc p q, M - d * (t - w) ≤ k * psiSquareSlope t) :
    M * (q - p) - d / 2 * (q - w) ^ 2 ≤ k * (psiSquarePrimitive q - psiSquarePrimitive p) := by
  have hf :=
    psi_segment_affine hp hpq (k := k) (C := M + d * w) (D := -d)
      (fun _ ht => by linarith only [h _ ht])
  linarith only [hf, mul_nonneg hd (sq_nonneg (p - w))]

/-- Two affine lower bounds on the signed slope for arguments at
least a. The field sign chooses one of the two error signs. The
fields left and right give the lines of slopes c and minus d meeting
at height M over w. This packages the pointwise input for the area
calculation. Positivity of the coefficients is imposed at use sites. -/
structure PsiSlopeSides (a k M w c d : ℝ) : Prop where
  sign : k = 1 ∨ k = -1
  left : ∀ t ≥ a, t ≤ w → M - c * (w - t) ≤ k * psiSquareSlope t
  right : ∀ t ≥ a, w ≤ t → M - d * (t - w) ≤ k * psiSquareSlope t

/-- Integrate the two affine sides from p to q, allowing the peak
to fall outside this interval. Splitting at w when possible gives
the loss as the sum of two triangular areas. -/
theorem psiSquarePrimitive_segment {a k M w c d p q : ℝ} (hs : PsiSlopeSides a k M w c d)
    (ha : 0 < a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hp : a ≤ p) (hpq : p ≤ q) :
    M * (q - p) - c / 2 * (p - w) ^ 2 - d / 2 * (q - w) ^ 2 ≤
      k * (psiSquarePrimitive q - psiSquarePrimitive p) := by
  have hp0 := ha.trans_le hp
  rcases le_total w p with hwp | hpw
  · have hr :=
      psi_segment_right hp0 hpq hd (fun _ ht => hs.right _ (hp.trans ht.1) (hwp.trans ht.1))
    linarith only [hr, mul_nonneg hc (sq_nonneg (p - w))]
  rcases le_total q w with hqw | hwq
  · have hl := psi_segment_left hp0 hpq hc (fun _ ht => hs.left _ (hp.trans ht.1) (ht.2.trans hqw))
    linarith only [hl, mul_nonneg hd (sq_nonneg (q - w))]
  have hl := psi_segment_left hp0 hpw hc (fun _ ht => hs.left _ (hp.trans ht.1) ht.2)
  have hr :=
    psi_segment_right (hp0.trans_le hpw) hwq hd
      (fun _ ht => hs.right _ ((hp.trans hpw).trans ht.1) ht.1)
  linarith only [hl, hr]

/-- The integrated squared displacement over a box of width h is
the width times the squared midpoint displacement plus h squared
over twelve. Evaluate a cubic primitive at both endpoints. -/
private theorem psi_square_integral (p w h : ℝ) :
    (∫ t in (0 : ℝ)..h, (p + t - w) ^ 2) = h * ((p + h / 2 - w) ^ 2 + h ^ 2 / 12) := by
  have hc : Continuous (fun t : ℝ => (p + t - w) ^ 2) :=
    ((continuous_const.add continuous_id').sub continuous_const).pow 2
  have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (p + x - w) ^ 3 / 3) ((p + t - w) ^ 2) t := by
    intro t
    have he := ((((hasDerivAt_id' t).const_add p).sub_const w).pow 3).div_const 3
    convert he using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable 0 h)]
  ring

/-- The mean of the two triangular losses over a displacement from
zero to h uses only the midpoint displacements and h squared over
twelve. The rectangle identity recovers the original secant integral
with its sign. No count of jump locations is used. -/
theorem psiSquareSecant_lower {a k M w c d p q h : ℝ} (hs : PsiSlopeSides a k M w c d) (ha : 0 < a)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hp : a ≤ p) (hpq : p ≤ q) (hh : 0 < h) :
    M * (q - p) - c / 2 * ((p + h / 2 - w) ^ 2 + h ^ 2 / 12) -
        d / 2 * ((q + h / 2 - w) ^ 2 + h ^ 2 / 12) ≤
      k * ∫ v in p..q, psiSquareSecant h v := by
  have hp0 := ha.trans_le hp
  have hq0 := hp0.trans_le hpq
  have hs₁ := psi_primitive_shift (show 0 < p + 0 by simpa only [add_zero] using hp0) hh.le
  have hs₂ := psi_primitive_shift (show 0 < q + 0 by simpa only [add_zero] using hq0) hh.le
  have hi (l r : ℝ) :
    IntervalIntegrable (fun t : ℝ => r / 2 * (l + t - w) ^ 2) MeasureTheory.volume 0 h := by
    have hf : Continuous (fun t : ℝ => (l + t - w) ^ 2) :=
      ((continuous_const.add continuous_id').sub continuous_const).pow 2
    exact (hf.intervalIntegrable 0 h).const_mul _
  have h₁ := (intervalIntegrable_const (c := M * (q - p))).sub (hi p c)
  have hr :=
    intervalIntegral.integral_mono_on hh.le (h₁.sub (hi q d)) ((hs₂.sub hs₁).const_mul k)
      (fun t ht => by
        have hl :=
          psiSquarePrimitive_segment hs ha hc hd (hp.trans (le_add_of_nonneg_right ht.1))
            (add_le_add_left hpq t)
        rw [add_sub_add_right_eq_sub] at hl
        exact hl)
  rw [intervalIntegral.integral_sub h₁ (hi q d),
    intervalIntegral.integral_sub intervalIntegrable_const (hi p c),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, psi_square_integral,
    psi_square_integral] at hr
  rw [psiSquareSecant_integral hp0 hpq hh, ← mul_div_assoc, le_div_iff₀ hh]
  linarith only [hr]

/-- Whenever a pair of affine sides holds from a positive a onward
and the secant base interval lies inside the integration interval,
the signed integrated lower bound minus the threshold area gives
a lower bound for the measured positive excess. -/
theorem psiSquareExcess_sides {a b k M w c d p q h : ℝ} (hs : PsiSlopeSides a k M w c d)
    (ha : 0 < a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hp : a ≤ p) (hpq : p ≤ q) (hq : q ≤ b) (hh : 0 < h)
    (B : ℝ) :
    (M - B) * (q - p) - c / 2 * ((p + h / 2 - w) ^ 2 + h ^ 2 / 12) -
        d / 2 * ((q + h / 2 - w) ^ 2 + h ^ 2 / 12) ≤
      psiSquareExcess a b h B := by
  have hr := psiSquareSecant_lower hs ha hc hd hp hpq hh
  have he :=
    (psiSquareSecant_le_excess (ha.trans_le hp) hpq hh hs.sign B).trans
      (psiSquareExcess_mono ha hh hp hq B)
  linarith only [hr, he]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
