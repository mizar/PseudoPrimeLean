/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Compat.Exponential
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroHeadOrdinateInterpolation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Cancellation between two ordinates near an odd half turn -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The denominator of an ordinate term has norm at least its positive height.
Take the imaginary part before estimating the reciprocal. -/
private theorem height_le_norm {g : ℝ} (hg : 0 < g) :
    g ≤ ‖((1 / 2 : ℝ) : ℂ) + Complex.I * (g : ℂ)‖ := by
  have h := Complex.abs_im_le_norm (((1 / 2 : ℝ) : ℂ) + Complex.I * (g : ℂ))
  simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.ofReal_re,
    Complex.I_im, zero_mul, one_mul, zero_add, abs_of_pos hg] using h

/-- The numerator of the term at real height g and argument v lies on the unit circle.
Reorder the factors to apply the complex exponential norm identity. -/
private theorem phase_unit (v g : ℝ) : ‖Complex.exp (Complex.I * (v : ℂ) * (g : ℂ))‖ = 1 := by
  rw [mul_assoc, ← Complex.ofReal_mul, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- At any positive height g the real term has absolute value at most 2/g.
This ensures that unpaired indices have nonnegative slack for either sign. -/
theorem abs_ordinateTerm_le {v g : ℝ} (hg : 0 < g) : |ordinateTerm v g| ≤ 2 / g := by
  have h := Complex.abs_re_le_norm (ordinatePhase v g)
  rw [ordinatePhase, norm_div, phase_unit] at h
  rw [ordinateTerm, ordinatePhase, abs_mul, abs_of_pos (by norm_num only : (0 : ℝ) < 2)]
  rw [← mul_one_div (2 : ℝ) g]
  exact
    mul_le_mul_of_nonneg_left
      (h.trans (div_le_div_of_nonneg_left zero_le_one hg (height_le_norm hg))) (by norm_num only)

/-- Subtract an odd multiple of π from the phase difference. Factoring the
first exponential then reduces cancellation to the chord bound at zero. -/
private theorem phase_chord {v a b w : ℝ} {m : ℕ} (hm : Odd m)
    (hw : |(b - a) * v - m * Real.pi| ≤ w) :
    ‖Complex.exp (Complex.I * (v : ℂ) * (a : ℂ)) + Complex.exp (Complex.I * (v : ℂ) * (b : ℂ))‖ ≤
      w := by
  let u := (b - a) * v - m * Real.pi
  have he :
    Complex.exp (Complex.I * (v : ℂ) * (b : ℂ)) =
      Complex.exp (Complex.I * (v : ℂ) * (a : ℂ)) * Complex.exp (Complex.I * (u : ℂ)) * (-1) := by
    rw [← hm.neg_one_pow (α := ℂ), ← Complex.exp_pi_mul_I, ← Complex.exp_natCast_mul, ←
      Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [u, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  rw [he, mul_neg_one, ← sub_eq_add_neg, ← mul_one_sub, norm_mul, phase_unit, one_mul, norm_sub_rev]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans ((Real.norm_eq_abs u).le.trans hw)

/-- For two ordered positive ordinates, the difference of the complex
reciprocals is bounded by the difference of the real reciprocals. Apply
the inverse subtraction formula and bound each denominator by its height. -/
private theorem reciprocal_gap {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ‖(((1 / 2 : ℝ) : ℂ) + Complex.I * (a : ℂ))⁻¹ - (((1 / 2 : ℝ) : ℂ) + Complex.I * (b : ℂ))⁻¹‖ ≤
      a⁻¹ - b⁻¹ := by
  have hb := ha.trans hab
  rw [inv_sub_inv (ordinateDen_ne a) (ordinateDen_ne b), inv_sub_inv ha.ne' hb.ne',
    add_sub_add_left_eq_sub, ← mul_sub, ← Complex.ofReal_sub, norm_div, norm_mul, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)]
  exact
    div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) (mul_pos ha hb)
      (mul_le_mul (height_le_norm ha) (height_le_norm hb) hb.le (norm_nonneg _))

/-- When the phase gap differs from an odd multiple of π by at most w,
split the complex sum into a reciprocal difference and a short chord.
The latter has the larger ordinate as its denominator. -/
private theorem phase_pair_norm {a b v w : ℝ} {m : ℕ} (ha : 0 < a) (hab : a < b) (hm : Odd m)
    (hw : |(b - a) * v - m * Real.pi| ≤ w) :
    ‖ordinatePhase v a + ordinatePhase v b‖ ≤ a⁻¹ - b⁻¹ + w / b := by
  let e := fun g : ℝ => Complex.exp (Complex.I * (v : ℂ) * (g : ℂ))
  let d := fun g : ℝ => ((1 / 2 : ℝ) : ℂ) + Complex.I * (g : ℂ)
  have he :
    ordinatePhase v a + ordinatePhase v b = e a * ((d a)⁻¹ - (d b)⁻¹) + (e a + e b) / d b := by
    change e a / d a + e b / d b = _
    simp only [div_eq_mul_inv]
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_div, show ‖e a‖ = 1 from phase_unit v a, one_mul]
  exact
    add_le_add (reciprocal_gap ha hab)
      (div_le_div₀ ((abs_nonneg _).trans hw) (phase_chord hm hw) (ha.trans hab)
        (height_le_norm (ha.trans hab)))

/-- Two ordered positive ordinates with an odd half-turn gap up to w
save at least 2(2-w)/b in the absolute real sum compared with 2/a + 2/b.
Take real parts of the complex estimate before summing disjoint pairs. -/
theorem abs_ordinate_pair_le {a b v w : ℝ} {m : ℕ} (ha : 0 < a) (hab : a < b) (hm : Odd m)
    (hw : |(b - a) * v - m * Real.pi| ≤ w) :
    |ordinateTerm v a + ordinateTerm v b| ≤ 2 / a + 2 / b - 2 * (2 - w) / b := by
  rw [ordinateTerm, ordinateTerm, ← mul_add, ← Complex.add_re, abs_mul,
    abs_of_pos (by norm_num only : (0 : ℝ) < 2)]
  have h := (Complex.abs_re_le_norm _).trans (phase_pair_norm ha hab hm hw)
  exact (mul_le_mul_of_nonneg_left h (by norm_num only : (0 : ℝ) ≤ 2)).trans_eq (by ring)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
