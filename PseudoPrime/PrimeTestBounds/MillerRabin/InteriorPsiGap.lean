/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorPsiLower
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Scalar gap for the finite Chebyshev comparison -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The difference between the finite Chebyshev lower estimate and the
principal upper estimate at L = r/s and threshold J. -/
@[expose]
public noncomputable def interiorPsiGap (η s J r : ℝ) : ℝ :=
  interiorPsiLower η r - (32 - 2 * Real.log r) * r / s -
    (13700 * (r + r⁻¹) + 8800 * (Real.sqrt r + (Real.sqrt r)⁻¹) + 45000) / J

/-- The derivative of the scalar gap. Its terms are arranged so that the
negative contributions can be bounded by separate endpoint comparisons. -/
public theorem interior_psi_gap_deriv {η s J r : ℝ} (hr : 0 < r) (hs' : s ≠ 0) (hJ : J ≠ 0) :
    HasDerivAt (interiorPsiGap η s J)
      ((100 - 32 / s) + (2 / s - 8) * (Real.log r + 1) +
          (2 * Real.sqrt 17 - η * (46 + Real.log 17 - 6 * Real.log r)) / r -
        (13700 * (1 - (r ^ 2)⁻¹) + 4400 * ((Real.sqrt r)⁻¹ - (Real.sqrt r ^ 3)⁻¹)) / J)
      r := by
  have hl := Real.hasDerivAt_log hr.ne'
  have hs := Real.hasDerivAt_sqrt hr.ne'
  have hs0 := (Real.sqrt_pos.2 hr).ne'
  have h₁ := (hasDerivAt_const r (100 : ℝ)).sub (hl.const_mul 8)
  have h₂ := ((hasDerivAt_const r (26 : ℝ)).sub hl).sub_const (Real.log 17 / 2)
  have h₃ :=
    (((hl.const_mul 46).sub ((hl.pow 2).const_mul 3)).add (hl.mul_const (Real.log 17))).const_add
      (48 - 25 * Real.log 17 + Real.log 17 ^ 2 / 4)
  have hmain :=
    ((h₁.mul (hasDerivAt_id r)).sub (h₂.const_mul (2 * Real.sqrt 17))).sub (h₃.const_mul η)
  have hcon :=
    (((hasDerivAt_const r (32 : ℝ)).sub (hl.const_mul 2)).mul (hasDerivAt_id r)).div_const s
  have hcost :=
    ((((hasDerivAt_id r).add ((hasDerivAt_id r).inv hr.ne')).const_mul 13700).add
          ((hs.add (hs.inv hs0)).const_mul 8800)).add_const
      45000
  have h := (hmain.sub hcon).sub (hcost.div_const J)
  convert h using 1
  · funext x
    simp only [interiorPsiGap, interiorPsiLower, Pi.sub_apply, Pi.add_apply, Pi.pow_apply,
      Pi.mul_apply, Pi.inv_apply, id_eq]
    ring
  · norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.sub_apply, id_eq]
    field_simp [hr.ne', hs0, hs', hJ]
    ring

/-- On a positive radius interval, log and square-root endpoint bounds give
the explicit lower bound used by the derivative certificate. -/
public theorem interior_psi_slope_ge {η s J r a z₀ z₁ t₀ w₁ q₀ : ℝ} (hη : 0 ≤ η) (hJ : 0 < J)
    (ha : 0 < a) (har : a ≤ r) (ht₀ : 0 < t₀) (ht : t₀ ≤ Real.sqrt r) (hB : 2 / s - 8 ≤ 0)
    (hz₀ : z₀ ≤ Real.log r) (hz₁ : Real.log r ≤ z₁) (hw : Real.log 17 ≤ w₁) (hq : q₀ ≤ Real.sqrt 17)
    (hN : 2 * q₀ - η * (46 + w₁ - 6 * z₀) ≤ 0) :
    (100 - 32 / s) + (2 / s - 8) * (z₁ + 1) + (2 * q₀ - η * (46 + w₁ - 6 * z₀)) / a -
        (13700 + 4400 / t₀) / J ≤
      (100 - 32 / s) + (2 / s - 8) * (Real.log r + 1) +
          (2 * Real.sqrt 17 - η * (46 + Real.log 17 - 6 * Real.log r)) / r -
        (13700 * (1 - (r ^ 2)⁻¹) + 4400 * ((Real.sqrt r)⁻¹ - (Real.sqrt r ^ 3)⁻¹)) / J := by
  have hr := ha.trans_le har
  have hlog := mul_le_mul_of_nonpos_left (add_le_add_left hz₁ 1) hB
  have hmul :=
    mul_le_mul_of_nonneg_left
      (show 46 + Real.log 17 - 6 * Real.log r ≤ 46 + w₁ - 6 * z₀ by linarith only [hw, hz₀]) hη
  have hn :
    2 * q₀ - η * (46 + w₁ - 6 * z₀) ≤
      2 * Real.sqrt 17 - η * (46 + Real.log 17 - 6 * Real.log r) := by
    linarith only [hq, hmul]
  have hratio₀ := mul_le_mul_of_nonpos_left (inv_anti₀ ha har) hN
  have hratio :=
    (by simpa only [div_eq_mul_inv] using hratio₀ :
          (2 * q₀ - η * (46 + w₁ - 6 * z₀)) / a ≤ (2 * q₀ - η * (46 + w₁ - 6 * z₀)) / r).trans
      (div_le_div_of_nonneg_right hn hr.le)
  have htinv := inv_anti₀ ht₀ ht
  have hc₁ : 0 ≤ (r ^ 2)⁻¹ := by positivity
  have hc₂ : 0 ≤ (Real.sqrt r ^ 3)⁻¹ := by positivity
  have hcost :
    13700 * (1 - (r ^ 2)⁻¹) + 4400 * ((Real.sqrt r)⁻¹ - (Real.sqrt r ^ 3)⁻¹) ≤
      13700 + 4400 / t₀ := by
    rw [div_eq_mul_inv]
    linarith only [hc₁, hc₂, htinv]
  linarith only [hlog, hratio, div_le_div_of_nonneg_right hcost hJ.le]

/-- A positive left-endpoint gap and a nonnegative certified slope imply a
positive gap throughout the real radius interval. -/
public theorem interior_psi_gap_pos {η s J a b z₀ z₁ t₀ w₁ q₀ : ℝ} (hη : 0 ≤ η) (hs : 0 < s)
    (hJ : 0 < J) (ha : 0 < a) (ht₀ : 0 < t₀) (ht : t₀ ≤ Real.sqrt a) (hB : 2 / s - 8 ≤ 0)
    (hz₀ : z₀ ≤ Real.log a) (hz₁ : Real.log b ≤ z₁) (hw : Real.log 17 ≤ w₁) (hq : q₀ ≤ Real.sqrt 17)
    (hN : 2 * q₀ - η * (46 + w₁ - 6 * z₀) ≤ 0)
    (hslope :
      0 ≤
        (100 - 32 / s) + (2 / s - 8) * (z₁ + 1) + (2 * q₀ - η * (46 + w₁ - 6 * z₀)) / a -
          (13700 + 4400 / t₀) / J)
    (hbase : 0 < interiorPsiGap η s J a) {r : ℝ} (har : a ≤ r) (hrb : r ≤ b) :
    0 < interiorPsiGap η s J r := by
  have hd (x : ℝ) (hx : x ∈ Set.Icc a b) :=
    interior_psi_gap_deriv (η := η) (ha.trans_le hx.1) hs.ne' hJ.ne'
  have hm : MonotoneOn (interiorPsiGap η s J) (Set.Icc a b) := by
    apply
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    exact
      hslope.trans
        (interior_psi_slope_ge hη hJ ha hx'.1 ht₀ (ht.trans (Real.sqrt_le_sqrt hx'.1)) hB
          (hz₀.trans (Real.log_le_log ha hx'.1))
          ((Real.log_le_log (ha.trans_le hx'.1) hx'.2).trans hz₁) hw hq hN)
  exact hbase.trans_le (hm ⟨le_rfl, har.trans hrb⟩ ⟨har, hrb⟩ har)

/-- Rational enclosures for log and square root suffice to certify the
left-endpoint gap. Bound each signed term before subtracting the costs. -/
public theorem interior_psi_base_pos {η s J a zl zu wl wu q tlo thi : ℝ} (hη : 0 ≤ η) (hJ : 0 < J)
    (ha : 0 < a) (hB : 2 / s - 8 ≤ 0) (hz0 : 0 ≤ zl) (hzl : zl ≤ Real.log a) (hzu : Real.log a ≤ zu)
    (hw0 : 0 ≤ wl) (hwl : wl ≤ Real.log 17) (hwu : Real.log 17 ≤ wu) (hq : Real.sqrt 17 ≤ q)
    (ht0 : 0 < tlo) (htl : tlo ≤ Real.sqrt a) (htu : Real.sqrt a ≤ thi)
    (htail : 0 ≤ 26 - zl - wl / 2)
    (h :
      ((100 - 32 / s) + (2 / s - 8) * zu) * a - 2 * q * (26 - zl - wl / 2) -
          η * (48 + 46 * zu - 3 * zl ^ 2 - 25 * wl + zu * wu + wu ^ 2 / 4) -
          (13700 * (a + a⁻¹) + 8800 * (thi + tlo⁻¹) + 45000) / J >
        0) :
    0 < interiorPsiGap η s J a := by
  have hz : 0 ≤ Real.log a := hz0.trans hzl
  have hw : 0 ≤ Real.log 17 := hw0.trans hwl
  have hlin := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hzu hB) ha.le
  have hdiff : 26 - Real.log a - Real.log 17 / 2 ≤ 26 - zl - wl / 2 := by linarith only [hzl, hwl]
  have hroot :=
    (mul_le_mul_of_nonneg_left hdiff (Real.sqrt_nonneg 17)).trans
      (mul_le_mul_of_nonneg_right hq htail)
  have hmix := mul_le_mul hzu hwu hw (hz.trans hzu)
  have hzs := pow_le_pow_left₀ hz0 hzl 2
  have hws := pow_le_pow_left₀ hw hwu 2
  have hpoly :
    48 + 46 * Real.log a - 3 * Real.log a ^ 2 - 25 * Real.log 17 + Real.log a * Real.log 17 +
        Real.log 17 ^ 2 / 4 ≤
      48 + 46 * zu - 3 * zl ^ 2 - 25 * wl + zu * wu + wu ^ 2 / 4 := by
    linarith only [hzu, hzs, hwl, hmix, hws]
  have hc :
    13700 * (a + a⁻¹) + 8800 * (Real.sqrt a + (Real.sqrt a)⁻¹) + 45000 ≤
      13700 * (a + a⁻¹) + 8800 * (thi + tlo⁻¹) + 45000 := by
    linarith only [htu, inv_anti₀ ht0 htl]
  unfold interiorPsiGap interiorPsiLower
  have hp := mul_le_mul_of_nonneg_left hpoly hη
  have hcost := div_le_div_of_nonneg_right hc hJ.le
  simp only [div_eq_mul_inv] at h hlin hroot hp hcost ⊢
  nlinarith only [h, hlin, hroot, hp, hcost]

end PseudoPrime.PrimeTestBounds.MillerRabin
