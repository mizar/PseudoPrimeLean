/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevSecant
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sharp area from affine bounds on both sides of a Chebyshev error -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- If the distances from the center to the two translated endpoints
are z over c and z over d, completing both squares expresses the
area in terms of z squared. The centered h losses survive unchanged. -/
private theorem psi_sides_area {c d z h p q w : ℝ} (hl : c * (w - p - h / 2) = z)
    (hr : d * (q + h / 2 - w) = z) :
    c * d *
        (z * (q - p) - c / 2 * ((p + h / 2 - w) ^ 2 + h ^ 2 / 12) -
          d / 2 * ((q + h / 2 - w) ^ 2 + h ^ 2 / 12)) =
      (c + d) * (z ^ 2 / 2 - c * d * h ^ 2 / 24) := by
  have h₁ := congrArg (fun x : ℝ => d * (x - z) ^ 2) hl
  have h₂ := congrArg (fun x : ℝ => c * (x - z) ^ 2) hr
  linarith only [h₁, h₂]

/-- The area inequality at the two optimal distances implies a
square-root estimate. Multiply by the positive c and d, substitute
the completed square identity and divide by their positive sum. -/
private theorem psi_sides_sqrt {c d z h p q w D : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hl : c * (w - p - h / 2) = z) (hr : d * (q + h / 2 - w) = z)
    (he :
      z * (q - p) - c / 2 * ((p + h / 2 - w) ^ 2 + h ^ 2 / 12) -
          d / 2 * ((q + h / 2 - w) ^ 2 + h ^ 2 / 12) ≤
        D) :
    z ≤ Real.sqrt (2 * c * d / (c + d) * D + c * d * h ^ 2 / 12) := by
  have ht := mul_le_mul_of_nonneg_left he (mul_pos hc hd).le
  rw [psi_sides_area hl hr] at ht
  apply Real.le_sqrt_of_sq_le
  rw [← sub_le_iff_le_add, div_mul_eq_mul_div, le_div_iff₀ (add_pos hc hd)]
  linarith only [ht]

/-- For a two-sided input with height M above B, use translated
endpoints at the two optimal distances. The hypotheses ensure that
their base points lie inside the interval of measurement. -/
theorem psiSquareExcess_height {a b k M w c d h B : ℝ} (hs : PsiSlopeSides a k M w c d) (ha : 0 < a)
    (hc : 0 < c) (hd : 0 < d) (hh : 0 < h) (hm : B ≤ M) (hl : a ≤ w - (M - B) / c - h / 2)
    (hr : w + (M - B) / d - h / 2 ≤ b) :
    M - B ≤ Real.sqrt (2 * c * d / (c + d) * psiSquareExcess a b h B + c * d * h ^ 2 / 12) := by
  have hpq : w - (M - B) / c - h / 2 ≤ w + (M - B) / d - h / 2 := by
    linarith only [div_nonneg (sub_nonneg.mpr hm) hc.le, div_nonneg (sub_nonneg.mpr hm) hd.le]
  refine psi_sides_sqrt hc hd ?_ ?_ (psiSquareExcess_sides hs ha hc.le hd.le hl hpq hr hh B)
  · rw [show w - (w - (M - B) / c - h / 2) - h / 2 = (M - B) / c by ring, mul_div_cancel₀ _ hc.ne']
  rw [show w + (M - B) / d - h / 2 + h / 2 - w = (M - B) / d by ring, mul_div_cancel₀ _ hd.ne']

/-- For c at least α and α at least two, the distance z over c
plus the displacement δ is at most half u if z plus α δ is at most u.
This confines the two optimized base points to the original interval. -/
private theorem psi_sides_radius {u α δ z c : ℝ} (ha : 2 ≤ α) (hc : α ≤ c) (hz : 0 ≤ z)
    (hm : z + α * δ ≤ u) (hu : 0 < u) : z / c + δ ≤ u / 2 := by
  have ha0 := two_pos.trans_le ha
  have he := div_le_div_of_nonneg_left hz ha0 hc
  refine (add_le_add_left he δ).trans ?_
  rw [← le_sub_iff_add_le, div_le_iff₀ ha0]
  linarith only [hm, mul_le_mul_of_nonneg_right ha hu.le]

/-- When M is obtained by lowering an error of size at most u by
α δ and the peak moves by at most δ, both translated endpoints fit
in the global interval. This yields the square-root estimate with
no separate hypothesis on the height above the threshold. -/
theorem psiSquareExcess_displaced {u k M w c d h B α δ : ℝ} (hs : PsiSlopeSides (u / 4) k M w c d)
    (hu : 0 < u) (ha : 2 ≤ α) (hc : α ≤ c) (hd : α ≤ d) (hh : 0 < h) (hw : h ≤ u / 4) (hb : 0 ≤ B)
    (hl : u - δ ≤ w) (hr : w ≤ u + δ) (hm : M + α * δ ≤ u) :
    M - B ≤
      Real.sqrt
        (2 * c * d / (c + d) * psiSquareExcess (u / 4) (3 * u / 2) h B + c * d * h ^ 2 / 12) := by
  rcases le_total M B with hmb | hmb
  · exact (sub_nonpos.mpr hmb).trans (Real.sqrt_nonneg _)
  have ht : M - B + α * δ ≤ u := by linarith only [hm, hb]
  have he := sub_nonneg.mpr hmb
  have ha0 := two_pos.trans_le ha
  exact
    psiSquareExcess_height hs (by linarith only [hu]) (ha0.trans_le hc) (ha0.trans_le hd) hh hmb
      (by linarith only [hl, hw, hu, psi_sides_radius ha hc he ht hu])
      (by linarith only [hr, hh, psi_sides_radius ha hd he ht hu])

/-- One-sided rates on the ray from a. The fields fallSlope and
riseSlope order the positive constants α and γ. The field shift
specifies a nonnegative displacement δ. The fields fall and rise
bound the decrease and increase of the signed slope, respectively.
Only the increase can incur a fixed loss, equal to (α + γ) δ. -/
structure PsiSlopeBounds (a α γ δ : ℝ) : Prop where
  fallSlope : 2 ≤ α
  riseSlope : α ≤ γ
  shift : 0 ≤ δ
  fall : ∀ v ≥ a, ∀ t ≥ v, psiSquareSlope v ≤ psiSquareSlope t + α * (t - v)
  rise : ∀ v ≥ a, ∀ t ≥ v, psiSquareSlope t ≤ psiSquareSlope v + γ * (t - v) + (α + γ) * δ

/-- For the positive sign, fall and rise give intersecting lower
lines with their intersection displaced to the right by δ. On the
intervening segment the left line is below the fall estimate. -/
theorem PsiSlopeBounds.positive {a α γ δ u b : ℝ} (hs : PsiSlopeBounds a α γ δ) (ha : a ≤ b)
    (hb : b ≤ u) : PsiSlopeSides b 1 (psiSquareSlope u - α * δ) (u + δ) γ α := by
  have hp := two_pos.trans_le hs.fallSlope
  have hslope := (add_pos hp (hp.trans_le hs.riseSlope)).le
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · intro t ht htw
    rcases le_total t u with htu | hut
    · linarith only [hs.rise t (ha.trans ht) u htu]
    linarith only [hs.fall u (ha.trans hb) t hut, mul_nonneg hslope (sub_nonneg.mpr htw)]
  intro t _ hwt
  have hut := (le_add_of_nonneg_right hs.shift).trans hwt
  linarith only [hs.fall u (ha.trans hb) t hut]

/-- For a negative error, negating the slope reverses the two
rates. The lower lines now meet δ to the left of u, with the
same loss α δ in height. -/
theorem PsiSlopeBounds.negative {a α γ δ u b : ℝ} (hs : PsiSlopeBounds a α γ δ) (ha : a ≤ b)
    (hb : b ≤ u) : PsiSlopeSides b (-1) (-psiSquareSlope u - α * δ) (u - δ) α γ := by
  have hp := two_pos.trans_le hs.fallSlope
  have hslope := (add_pos hp (hp.trans_le hs.riseSlope)).le
  refine ⟨Or.inr rfl, ?_, ?_⟩
  · intro t ht htw
    have htu := htw.trans (sub_le_self _ hs.shift)
    linarith only [hs.fall t (ha.trans ht) u htu]
  intro t ht hwt
  rcases le_total t u with htu | hut
  · linarith only [hs.fall t (ha.trans ht) u htu, mul_nonneg hslope (sub_nonneg.mpr hwt)]
  linarith only [hs.rise u (ha.trans hb) t hut]

/-- For either sign of the error, rates valid from a at most u
over four imply the two-sided area bound at u squared. The square
root contains the excess times twice the parallel combination of
the slopes, and the variance h squared over twelve times their
product. The displacement costs α δ outside the square root. -/
theorem psi_error_two_sides {a α γ δ u h B : ℝ} (hs : PsiSlopeBounds a α γ δ) (hu : 0 < u)
    (ha : a ≤ u / 4) (hh : 0 < h) (hw : h ≤ u / 4) (hb : 0 ≤ B) :
    |Chebyshev.psi (u ^ 2) - u ^ 2| / Real.sqrt (u ^ 2) ≤
      B + α * δ +
        Real.sqrt
          (2 * α * γ / (α + γ) * psiSquareExcess (u / 4) (3 * u / 2) h B + α * γ * h ^ 2 / 12) := by
  have hl : u / 4 ≤ u := by linarith only [hu]
  have hm := psiSquareSlope_le hu
  rw [← psiSquareSlope_abs hu, ← sub_le_iff_le_add', add_comm B, ← sub_sub]
  rcases le_total 0 (psiSquareSlope u) with hp | hn
  · rw [abs_of_nonneg hp] at hm ⊢
    rw [mul_right_comm 2 α γ, add_comm α γ, mul_comm α γ]
    exact
      psiSquareExcess_displaced (hs.positive ha hl) hu hs.fallSlope hs.riseSlope le_rfl hh hw hb
        (by linarith only [hs.shift]) le_rfl (by linarith only [hm])
  rw [abs_of_nonpos hn] at hm ⊢
  exact
    psiSquareExcess_displaced (hs.negative ha hl) hu hs.fallSlope le_rfl hs.riseSlope hh hw hb
      le_rfl (by linarith only [hs.shift]) (by linarith only [hm])

/-- On an interval of length h whose endpoints have equal loss
from the peak, the sum of the two triangular areas equals the
common loss times h over two. Write the displacement as a fraction
of h to avoid any count of points within the interval. -/
private theorem psi_balanced_area {c d w p h : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hp : p = w - d * h / (c + d)) :
    c / 2 * (p - w) ^ 2 + d / 2 * (p + h - w) ^ 2 = c * d / (c + d) * h / 2 * h := by
  have hl : c * (w - p) = c * d / (c + d) * h := by
    rw [hp, sub_sub_cancel, ← mul_div_assoc, div_mul_eq_mul_div, mul_assoc]
  have hr : d * (p + h - w) = c * d / (c + d) * h := by
    rw [hp, show w - d * h / (c + d) + h - w = h - d * h / (c + d) by ring, mul_sub, ←
      mul_div_assoc, div_mul_eq_mul_div, sub_eq_iff_eq_add, ← add_div,
      eq_div_iff (add_pos hc hd).ne']
    ring
  have h₁ := congrArg (fun t => t * (w - p)) hl
  have h₂ := congrArg (fun t => t * (p + h - w)) hr
  linarith only [h₁, h₂]

/-- For affine lower bounds meeting at w with rates c and d, one
secant of length h controls the height M with cost cd h over twice
their sum. Use the segment whose two endpoints have equal loss. -/
theorem psiSquareSecant_balanced {a k M w c d h : ℝ} (hs : PsiSlopeSides a k M w c d) (ha : 0 < a)
    (hc : 0 < c) (hd : 0 < d) (hh : 0 < h) (hp : a ≤ w - d * h / (c + d)) :
    M ≤ |psiSquareSecant h (w - d * h / (c + d))| + c * d / (c + d) * h / 2 := by
  let p := w - d * h / (c + d)
  have he := psiSquarePrimitive_segment hs ha hc.le hd.le hp (le_add_of_nonneg_right hh.le)
  have ht : k * psiSquareSecant h p ≤ |psiSquareSecant h p| := by
    rcases hs.sign with hk | hk
    · rw [hk, one_mul]
      exact le_abs_self _
    rw [hk, neg_one_mul]
    exact neg_le_abs _
  change M ≤ |psiSquareSecant h p| + _
  rw [add_sub_cancel_left, ← sub_add_eq_sub_sub,
    psi_balanced_area hc hd (p := p) (w := w) (h := h) rfl] at he
  have hm :
    k * psiSquareSecant h p * h = k * (psiSquarePrimitive (p + h) - psiSquarePrimitive p) := by
    rw [psiSquareSecant, mul_assoc, div_mul_cancel₀ _ hh.ne']
  apply (mul_le_mul_iff_of_pos_right hh).mp
  change
    M * h - c * d / (c + d) * h / 2 * h ≤
      k * (psiSquarePrimitive (p + h) - psiSquarePrimitive p) at he
  linarith only [he, hm, mul_le_mul_of_nonneg_right ht hh.le]

/-- For positive slopes the prescribed displacement d h
over their sum lies between zero and h. Only the upper bound is
needed to place the two base points above u over four. -/
private theorem psi_displacement_le {c d h : ℝ} (hc : 0 < c) (hd : 0 < d) (hh : 0 < h) :
    d * h / (c + d) ≤ h := by
  rw [div_le_iff₀ (add_pos hc hd)]
  linarith only [mul_pos hc hh]

/-- With rise and fall bounds valid from u over four, the normalized
error at u squared is bounded by a displacement loss, a term linear
in h, and the larger of two explicit absolute secants. Select the
balanced interval for the actual sign. This uses four evaluations
of the primitive and no integral of a positive part. -/
theorem psi_error_two_secants {a α γ δ u h : ℝ} (hs : PsiSlopeBounds a α γ δ) (hu : 0 < u)
    (ha : a ≤ u / 4) (hh : 0 < h) (hw : h ≤ u / 4) :
    |Chebyshev.psi (u ^ 2) - u ^ 2| / Real.sqrt (u ^ 2) ≤
      α * δ + α * γ / (α + γ) * h / 2 +
        max |psiSquareSecant h (u + δ - α * h / (α + γ))|
          |psiSquareSecant h (u - δ - γ * h / (α + γ))| := by
  have hp := two_pos.trans_le hs.fallSlope
  have hg := hp.trans_le hs.riseSlope
  have hp0 : 0 < u / 4 := by linarith only [hu]
  have hl : u / 4 ≤ u := by linarith only [hu]
  rw [← psiSquareSlope_abs hu]
  rcases le_total |psiSquareSlope u| (α * δ) with hm | hm
  · have he := div_pos (mul_pos (div_pos (mul_pos hp hg) (add_pos hp hg)) hh) two_pos
    exact
      (hm.trans (le_add_of_nonneg_right he.le)).trans
        (le_add_of_nonneg_right ((abs_nonneg _).trans (le_max_left _ _)))
  have hsδ : 2 * δ ≤ u :=
    (mul_le_mul_of_nonneg_right hs.fallSlope hs.shift).trans (hm.trans (psiSquareSlope_le hu))
  rcases le_total 0 (psiSquareSlope u) with hs₁ | hs₂
  · have he :=
      psiSquareSecant_balanced (hs.positive ha hl) hp0 hg hp hh
        (by linarith only [psi_displacement_le hg hp hh, hs.shift, hw, hu])
    rw [mul_comm γ α, add_comm γ α] at he
    rw [abs_of_nonneg hs₁]
    refine le_trans ?_ (add_le_add_right (le_max_left _ _) _)
    linarith only [he]
  have he :=
    psiSquareSecant_balanced (hs.negative ha hl) hp0 hp hg hh
      (by linarith only [psi_displacement_le hp hg hh, hsδ, hw])
  rw [abs_of_nonpos hs₂]
  refine le_trans ?_ (add_le_add_right (le_max_right _ _) _)
  linarith only [he]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
