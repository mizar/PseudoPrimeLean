/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorRhLower
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Scalar gap for the retained-term RH lower estimate -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Difference between the RH lower estimate and the interior cost at radius
r, slope 1/s and index threshold J. -/
@[expose]
public noncomputable def interiorRhGap (s J r : ℝ) : ℝ :=
  interiorRhLower r - (32 - 2 * Real.log r) * r / s -
    (13700 * (r + r⁻¹) + 8800 * (Real.sqrt r + (Real.sqrt r)⁻¹) + 45000) / J

/-- Differentiate the RH gap at a positive radius, retaining the contribution
of the reciprocal square root. -/
public theorem interior_rh_gap_deriv {s J r : ℝ} (hr : 0 < r) (hs' : s ≠ 0) (hJ : J ≠ 0) :
    HasDerivAt (interiorRhGap s J)
      ((100 - 32 / s) + (2 / s - 8) * (Real.log r + 1) -
            (19 / 30 : ℝ) * (66 - 6 * Real.log r) / Real.sqrt r +
          (98717 / 6000 : ℝ) / r +
          ((63 / 5 : ℝ) * Real.log r - 819 / 5) / (r * Real.sqrt r) -
        (13700 * (1 - (r ^ 2)⁻¹) + 4400 * ((Real.sqrt r)⁻¹ - (Real.sqrt r ^ 3)⁻¹)) / J)
      r := by
  have hl := Real.hasDerivAt_log hr.ne'
  have hs := Real.hasDerivAt_sqrt hr.ne'
  have hs0 := (Real.sqrt_pos.2 hr).ne'
  have h₁ := ((hl.const_mul 8).const_sub 100).mul (hasDerivAt_id r)
  have h₂ := (((hl.const_mul 12).const_sub 156).mul hs).const_mul (19 / 30 : ℝ)
  have h₃ := (((hl.const_mul 2).const_sub 48).sub_const (Real.log 16)).const_mul (98717 / 12000 : ℝ)
  have h₄ := ((hl.const_mul (126 / 5 : ℝ)).const_sub (1386 / 5 : ℝ)).div hs hs0
  have hmain := (((h₁.sub h₂).sub h₃).add_const (59 / 5 : ℝ)).add h₄
  have hcon := (((hl.const_mul 2).const_sub 32).mul (hasDerivAt_id r)).div_const s
  have hcost :=
    ((((hasDerivAt_id r).add ((hasDerivAt_id r).inv hr.ne')).const_mul 13700).add
          ((hs.add (hs.inv hs0)).const_mul 8800)).add_const
      45000
  have h := (hmain.sub hcon).sub (hcost.div_const J)
  convert h using 1
  · funext x
    simp only [interiorRhGap, interiorRhLower, Pi.sub_apply, Pi.add_apply, Pi.div_apply,
      Pi.mul_apply, Pi.inv_apply, id_eq]
    ring
  · norm_num only [Pi.sub_apply, Nat.cast_ofNat, id_eq]
    rw [← Real.sq_sqrt hr.le, Real.sqrt_sq (Real.sqrt_nonneg r)]
    have hi : (Real.sqrt r ^ 2)⁻¹ * Real.sqrt r = (Real.sqrt r)⁻¹ := by
      rw [← inv_pow, sq, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
    simp only [neg_mul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hs0), hi]
    apply mul_right_cancel₀ (mul_ne_zero hs' hJ)
    simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
    ring

/-- Enclosures of log and square root imply a positive base gap by
bounding the signed terms independently. -/
public theorem interior_rh_base_pos {s J a zl zu wl tl tu : ℝ} (hJ : 0 < J) (ha : 0 < a)
    (hB : 2 / s - 8 ≤ 0) (htl : 0 < tl) (hl : zl ≤ Real.log a) (hu : Real.log a ≤ zu)
    (hw : wl ≤ Real.log 16) (hsl : tl ≤ Real.sqrt a) (hsu : Real.sqrt a ≤ tu)
    (hm : 0 ≤ 156 - 12 * zl) (hp : 0 ≤ 1386 / 5 - (126 / 5 : ℝ) * zu)
    (hgap :
      0 <
        ((100 - 32 / s) + (2 / s - 8) * zu) * a - (19 / 30 : ℝ) * (156 - 12 * zl) * tu -
              (98717 / 12000 : ℝ) * (48 - 2 * zl - wl) +
            59 / 5 +
            (1386 / 5 - (126 / 5 : ℝ) * zu) / tu -
          (13700 * (a + a⁻¹) + 8800 * (tu + tl⁻¹) + 45000) / J) :
    0 < interiorRhGap s J a := by
  have hlin := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hu hB) ha.le
  have hmain₁ : 156 - 12 * Real.log a ≤ 156 - 12 * zl := by linarith only [hl]
  have hmain :=
    (mul_le_mul_of_nonneg_right hmain₁ (Real.sqrt_nonneg a)).trans
      (mul_le_mul_of_nonneg_left hsu hm)
  have hc₁ : 1386 / 5 - (126 / 5 : ℝ) * zu ≤ 1386 / 5 - (126 / 5 : ℝ) * Real.log a := by
    linarith only [hu]
  have hc :=
    (div_le_div_of_nonneg_left hp (Real.sqrt_pos.2 ha) hsu).trans
      (div_le_div_of_nonneg_right hc₁ (Real.sqrt_nonneg a))
  have hcost :
    13700 * (a + a⁻¹) + 8800 * (Real.sqrt a + (Real.sqrt a)⁻¹) + 45000 ≤
      13700 * (a + a⁻¹) + 8800 * (tu + tl⁻¹) + 45000 := by
    linarith only [hsu, inv_anti₀ htl hsl]
  have hcost' := div_le_div_of_nonneg_right hcost hJ.le
  unfold interiorRhGap interiorRhLower
  simp only [div_eq_mul_inv] at hgap hlin hc hcost' ⊢
  nlinarith only [hgap, hlin, hmain, hc, hcost', hl, hw]

/-- The RH gap has a positive derivative whenever the rational lower
slope bound is positive. Negative reciprocal terms use lower denominators. -/
public theorem interior_rh_slope_nonneg {s J a z₀ z₁ t₀ r : ℝ} (hs : 0 < s) (hJ : 0 < J)
    (ha : 0 < a) (har : a ≤ r) (ht₀ : 0 < t₀) (ht : t₀ ≤ Real.sqrt r) (hB : 2 / s - 8 ≤ 0)
    (hz₀ : z₀ ≤ Real.log r) (hz₁ : Real.log r ≤ z₁) (hz : z₀ ≤ 11)
    (hcert :
      0 ≤
        (100 - 32 / s) + (2 / s - 8) * (z₁ + 1) - (19 / 30 : ℝ) * (66 - 6 * z₀) / t₀ +
            ((63 / 5 : ℝ) * z₀ - 819 / 5) / (a * t₀) -
          (13700 + 4400 / t₀) / J) :
    0 ≤ deriv (interiorRhGap s J) r := by
  have hr := ha.trans_le har
  have hlog := mul_le_mul_of_nonpos_left (add_le_add_left hz₁ 1) hB
  have htinv := inv_anti₀ ht₀ ht
  have hscale := mul_le_mul har ht ht₀.le hr.le
  have hneg₁ : -(19 / 30 : ℝ) * (66 - 6 * z₀) ≤ 0 := by linarith only [hz]
  have hneg₂ : (63 / 5 : ℝ) * z₀ - 819 / 5 ≤ 0 := by linarith only [hz]
  have hlow₁ : -(19 / 30 : ℝ) * (66 - 6 * z₀) ≤ -(19 / 30 : ℝ) * (66 - 6 * Real.log r) := by
    linarith only [hz₀]
  have hlow₂ : (63 / 5 : ℝ) * z₀ - 819 / 5 ≤ (63 / 5 : ℝ) * Real.log r - 819 / 5 := by
    linarith only [hz₀]
  have hrec₁ :=
    (mul_le_mul_of_nonpos_left htinv hneg₁).trans
      (mul_le_mul_of_nonneg_right hlow₁ (inv_nonneg.mpr (Real.sqrt_nonneg r)))
  have hrec₂ :=
    (mul_le_mul_of_nonpos_left (inv_anti₀ (mul_pos ha ht₀) hscale) hneg₂).trans
      (mul_le_mul_of_nonneg_right hlow₂ (inv_nonneg.mpr (mul_nonneg hr.le (Real.sqrt_nonneg r))))
  have hc₁ : 0 ≤ (r ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have hc₂ : 0 ≤ (Real.sqrt r ^ 3)⁻¹ := inv_nonneg.mpr (pow_nonneg (Real.sqrt_nonneg _) _)
  have hcost :
    13700 * (1 - (r ^ 2)⁻¹) + 4400 * ((Real.sqrt r)⁻¹ - (Real.sqrt r ^ 3)⁻¹) ≤
      13700 + 4400 / t₀ := by
    rw [div_eq_mul_inv]
    linarith only [hc₁, hc₂, htinv]
  have hd := div_le_div_of_nonneg_right hcost hJ.le
  have hp := div_nonneg (by norm_num only : (0 : ℝ) ≤ 98717 / 6000) hr.le
  rw [(interior_rh_gap_deriv hr hs.ne' hJ.ne').deriv]
  simp only [div_eq_mul_inv] at hcert hd hp hlog hrec₁ hrec₂ ⊢
  nlinarith only [hlog, hrec₁, hrec₂, hd, hp, hcert]

/-- A positive endpoint gap and a nonnegative slope on the whole radius
interval certify the retained-term RH comparison. -/
public theorem interior_rh_gap_pos {s J a b z₀ z₁ t₀ : ℝ} (hs : 0 < s) (hJ : 0 < J) (ha : 0 < a)
    (ht₀ : 0 < t₀) (ht : t₀ ≤ Real.sqrt a) (hB : 2 / s - 8 ≤ 0) (hz₀ : z₀ ≤ Real.log a)
    (hz₁ : Real.log b ≤ z₁) (hz : z₀ ≤ 11)
    (hcert :
      0 ≤
        (100 - 32 / s) + (2 / s - 8) * (z₁ + 1) - (19 / 30 : ℝ) * (66 - 6 * z₀) / t₀ +
            ((63 / 5 : ℝ) * z₀ - 819 / 5) / (a * t₀) -
          (13700 + 4400 / t₀) / J)
    (hbase : 0 < interiorRhGap s J a) {r : ℝ} (har : a ≤ r) (hrb : r ≤ b) :
    0 < interiorRhGap s J r := by
  have hd (x : ℝ) (hx : x ∈ Set.Icc a b) := interior_rh_gap_deriv (ha.trans_le hx.1) hs.ne' hJ.ne'
  have hm : MonotoneOn (interiorRhGap s J) (Set.Icc a b) := by
    apply
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have hy := interior_subset hx
    exact
      interior_rh_slope_nonneg hs hJ ha hy.1 ht₀ (ht.trans (Real.sqrt_le_sqrt hy.1)) hB
        (hz₀.trans (Real.log_le_log ha hy.1)) ((Real.log_le_log (ha.trans_le hy.1) hy.2).trans hz₁)
        hz hcert
  exact hbase.trans_le (hm ⟨le_rfl, har.trans hrb⟩ ⟨har, hrb⟩ har)

end PseudoPrime.PrimeTestBounds.MillerRabin
