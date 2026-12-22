/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideSeed
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WidePower
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleEM8
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleEndpoints
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.WideCenters
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleCenters

/-! # Euler–Maclaurin error at the additional heights -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Bound the rising factorial of length eight throughout the height
range of each box using the triangle inequality for each factor. -/
private theorem wide_rising (t r : ℝ) (ht : |t| ≤ r + 1) :
    ‖∏ j ∈ Finset.range 8, ((((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + j)‖ ≤ (r + 9) ^ 8 := by
  rw [norm_prod]
  apply
    le_trans _
      (show (∏ _j ∈ Finset.range 8, (r + 9)) ≤ (r + 9) ^ 8 by
        rw [Finset.prod_const, Finset.card_range])
  apply Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _)
  intro j hj
  have hj' : (j : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  rw [Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos one_pos),
    norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  linarith only [ht, hj']

/-- A rational budget for the eighth-order tail and the finite
power sum at both endpoints of the box centered at r. -/
@[expose]
def wideError (r : ℚ) : ℚ :=
  (r + 9) ^ 8 / 40320 * (1 / 30 * (1 / 32 ^ 15 / (15 / 2))) + 2 / 10 ^ 8

/-- Use the center-dependent rising factorial bound at cutoff 1024.
The half-integral tail power is an exact rational at this cutoff. -/
private theorem wide_tail {t r : ℝ} (ht : |t| ≤ r + 1) :
    ‖riemannZeta (↑(1 / 2 : ℝ) + ↑t * Complex.I) - finiteEM8At 1024 t‖ ≤
      (r + 9) ^ 8 / 40320 * (1 / 30 * (1 / 32 ^ 15 / (15 / 2))) := by
  have hr : (↑(1 / 2 : ℝ) + ↑t * Complex.I : ℂ).re = 1 / 2 := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero, add_zero]
  have hi := norm_em8_tail_at_le hr (1024 : ℝ) (by norm_num only)
  rw [cutoff_power] at hi
  rw [zeta_eq_finiteEM8At 1024 (by decide) t, sub_sub_cancel_left, norm_neg, norm_mul, norm_div,
    Complex.norm_ofNat, Nat.cast_ofNat]
  have hp := div_le_div_of_nonneg_right (wide_rising t r ht) (by norm_num only : (0 : ℝ) ≤ 40320)
  exact
    mul_le_mul hp hi (norm_nonneg _)
      (div_nonneg (Even.pow_nonneg (by decide : Even 8) _) (by norm_num only))

/-- Index the new centers separately to reuse the first 300 sign proofs. -/
@[expose]
def extraCenter (i : Fin 180) : ℚ :=
  wideCenter ⟨300 + i.val, Nat.add_lt_add_left i.isLt 300⟩

/-- The grouped Euler–Maclaurin coefficients on the additional 360
endpoints are small enough for the shared power error budget. -/
private theorem extra_coefficients (i : Fin 180) :
    TriangleCoeffSmall (extraCenter i - 1 / 1000000) ∧
      TriangleCoeffSmall (extraCenter i + 1 / 1000000) := by
  unfold TriangleCoeffSmall
  revert i
  decide +kernel

/-- Both endpoints of each box lie on the billionth grid, as checked
directly from the proposed rational centers. -/
private theorem extra_heights :
    ∀ i : Fin 180,
      let r := extraCenter i
      (endpointHeight (r - 1 / 1000000) / (10 ^ 9 : ℚ) = r - 1 / 1000000) ∧
        (endpointHeight (r + 1 / 1000000) / (10 ^ 9 : ℚ) = r + 1 / 1000000) := by
  decide +kernel

/-- Test the two approximations at a given center, using the
center-dependent error margin in the rational dot product. -/
@[expose]
def extraCheck (i : Fin 180) : Bool :=
  let r := extraCenter i
  let p := endpointValue (endpointHeight (r - 1 / 1000000))
  let q := endpointValue (endpointHeight (r + 1 / 1000000))
  let e : ℚ := wideError r
  decide (p.1 * q.1 + p.2 * q.2 + e * (|p.1| + |q.1| + |p.2| + |q.2| + 2 * e) < 0)

/-- At a rational endpoint t within one unit of r, the analytic
remainder plus the finite-sum error bounds the complex distance. -/
private theorem wide_value_error {t r : ℚ} (ht : 0 ≤ t) (hu : t ≤ 787) (hd : t ≤ r + 1)
    (hc : TriangleCoeffSmall t) :
    ‖riemannZeta (↑(1 / 2 : ℝ) + ↑(t : ℝ) * Complex.I) -
          Analysis.rationalComplexCast (triangleValue t)‖ ≤
      (wideError r : ℝ) := by
  have hb : |(t : ℝ)| ≤ (r : ℝ) + 1 := by
    rw [abs_of_nonneg (by exact_mod_cast ht : (0 : ℝ) ≤ t)]
    exact_mod_cast hd
  rw [wideError]
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  exact
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (wide_tail hb) (triangle_finite_error (wide_powers ht hu) hc))

/-- The rational comparison absorbs the independent real and imaginary
errors on both sides of the box. Hence the true dot product is negative. -/
private theorem wide_dot {a b r : ℚ}
    (ha :
      ‖riemannZeta (↑(1 / 2 : ℝ) + ↑(a : ℝ) * Complex.I) -
            Analysis.rationalComplexCast (triangleValue a)‖ ≤
        (wideError r : ℝ))
    (hb :
      ‖riemannZeta (↑(1 / 2 : ℝ) + ↑(b : ℝ) * Complex.I) -
            Analysis.rationalComplexCast (triangleValue b)‖ ≤
        (wideError r : ℝ))
    (hd :
      let p := triangleValue a
          let q := triangleValue b
          let e := wideError r
          p.1 * q.1 + p.2 * q.2 + e * (|p.1| + |q.1| + |p.2| + |q.2| + 2 * e) < 0) :
    let z := riemannZeta (↑(1 / 2 : ℝ) + ↑(a : ℝ) * Complex.I)
    let w := riemannZeta (↑(1 / 2 : ℝ) + ↑(b : ℝ) * Complex.I)
    z.re * w.re + z.im * w.im < 0 := by
  have h1 :=
    dot_coordinate ((Complex.abs_re_le_norm _).trans ha) ((Complex.abs_re_le_norm _).trans hb)
  have h2 :=
    dot_coordinate ((Complex.abs_im_le_norm _).trans ha) ((Complex.abs_im_le_norm _).trans hb)
  dsimp only at hd ⊢
  have he := (Rat.cast_lt (K := ℝ)).mpr hd
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_abs, Rat.cast_zero, Rat.cast_ofNat] at he
  simp only [Analysis.rationalComplexCast] at h1 h2
  linarith only [h1, h2, he]

/-- A successful integer check supplies a critical-line root in the
new box by the two rational grid identities and the Hardy sign lemma. -/
theorem extra_root (i : Fin 180) (h : extraCheck i = true) :
    ∃ y ∈ Set.Icc ((extraCenter i : ℝ) - 1 / 1000000) ((extraCenter i : ℝ) + 1 / 1000000),
      riemannZeta (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) = 0 := by
  have hr : 14 < extraCenter i ∧ extraCenter i < 786 := wide_range _
  obtain ⟨h1, h2⟩ := extra_coefficients i
  obtain ⟨ha, hb⟩ := extra_heights i
  unfold extraCheck at h
  dsimp only at h
  rw [endpoint_value_eq, endpoint_value_eq, ha, hb] at h
  have hd :=
    wide_dot
      (wide_value_error (r := extraCenter i) (by linarith only [hr.1]) (by linarith only [hr.2])
        (by linarith only) h1)
      (wide_value_error (r := extraCenter i) (by linarith only [hr.1]) (by linarith only [hr.2])
        (by linarith only) h2)
      (of_decide_eq_true h)
  have hl : (14 : ℝ) < extraCenter i := by exact_mod_cast hr.1
  have hu : (extraCenter i : ℝ) < 786 := by exact_mod_cast hr.2
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat] at hd
  obtain ⟨y, hy, hz⟩ :=
    wide_zero_of_dot (hd := hd) (by linarith only [hl]) (by linarith only [hu]) (by linarith only)
      (by linarith only)
  exact ⟨y, ⟨hy.1.le, hy.2.le⟩, hz⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
