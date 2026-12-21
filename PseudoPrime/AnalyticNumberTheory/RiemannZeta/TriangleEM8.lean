/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleEndpoints
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaFiniteEM8
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleEndpoints

/-! # Cutoff-1024 endpoint approximation on the critical line -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Bound the rising factorial of length eight throughout the height
range of the 300 boxes using the triangle inequality for each factor. -/
private theorem rising_551 (t : ℝ) (ht : |t| ≤ 551) :
    ‖∏ j ∈ Finset.range 8, ((((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + j)‖ ≤ (560 : ℝ) ^ 8 := by
  rw [norm_prod]
  apply
    le_trans _
      (show (∏ _j ∈ Finset.range 8, (560 : ℝ)) ≤ 560 ^ 8 by
        rw [Finset.prod_const, Finset.card_range])
  apply Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _)
  intro j hj
  have hj' : (j : ℝ) < 8 := by exact_mod_cast Finset.mem_range.mp hj
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  rw [Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos one_pos),
    norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  linarith only [ht, hj']

/-- At 1024 the half-power is the integer 32, so the tail integral
majorant reduces to an exact rational number. -/
private theorem cutoff_power : (1024 : ℝ) ^ (-(15 / 2 : ℝ)) = 1 / 32 ^ 15 := by
  rw [Real.rpow_neg (by norm_num only : (0 : ℝ) ≤ 1024),
    show (15 / 2 : ℝ) = (1 / 2 : ℝ) * (15 : ℕ) by norm_num only,
    Real.rpow_mul (by norm_num only : (0 : ℝ) ≤ 1024), Real.rpow_natCast, ← Real.sqrt_eq_rpow,
    show Real.sqrt 1024 = 32 by
      rw [show (1024 : ℝ) = 32 ^ 2 by norm_num only,
        Real.sqrt_sq (by norm_num only : (0 : ℝ) ≤ 32)],
    one_div]

/-- For every ordinate of absolute value at most 551 the eighth-order
Euler–Maclaurin sum at 1024 has complex error at most three times
ten to the negative eighth. -/
theorem triangle_em8_error {t : ℝ} (ht : |t| ≤ 551) :
    ‖riemannZeta (↑(1 / 2 : ℝ) + ↑t * Complex.I) - finiteEM8At 1024 t‖ ≤ 3 / 10 ^ 8 := by
  have hr : (↑(1 / 2 : ℝ) + ↑t * Complex.I : ℂ).re = 1 / 2 := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero, add_zero]
  have hi := norm_em8_tail_at_le hr (1024 : ℝ) (by norm_num only)
  rw [cutoff_power] at hi
  rw [zeta_eq_finiteEM8At 1024 (by decide) t, sub_sub_cancel_left, norm_neg, norm_mul, norm_div,
    Complex.norm_ofNat, Nat.cast_ofNat]
  have hp := div_le_div_of_nonneg_right (rising_551 t ht) (by norm_num only : (0 : ℝ) ≤ 40320)
  exact (mul_le_mul hp hi (norm_nonneg _) (by norm_num only)).trans (by norm_num only)

/-- Componentwise error of the finite expression itself. It excludes
the analytic remainder, allowing rational interval checks. -/
@[expose]
def TriangleEM8Approx (t : ℝ) (p : ℚ × ℚ) : Prop :=
  |(finiteEM8At 1024 t).re - (p.1 : ℝ)| ≤ 2 / 10 ^ 8 ∧
    |(finiteEM8At 1024 t).im - (p.2 : ℝ)| ≤ 2 / 10 ^ 8

/-- Combine the analytic tail and finite component errors at an
endpoint in the certified height range. -/
theorem triangle_approx_of_em8 {t : ℝ} (ht : |t| ≤ 551) {p : ℚ × ℚ} (h : TriangleEM8Approx t p) :
    TriangleApprox t p := by
  have he := triangle_em8_error ht
  have hr := (Complex.abs_re_le_norm _).trans he
  have hi := (Complex.abs_im_le_norm _).trans he
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im] at hi
  exact
    ⟨(abs_sub_le _ _ _).trans ((add_le_add hr h.1).trans (by norm_num only)),
      (abs_sub_le _ _ _).trans ((add_le_add hi h.2).trans (by norm_num only))⟩

/-- The finite endpoint checks for a single rational center require
two enclosures of explicit finite expressions and one rational inequality. -/
@[expose]
def TriangleEM8Test (r : ℚ) : Prop :=
  ∃ p q : ℚ × ℚ,
    TriangleEM8Approx (↑(r - 1 / 1000000 : ℚ)) p ∧
      TriangleEM8Approx (↑(r + 1 / 1000000 : ℚ)) q ∧ TriangleDotTest p q

/-- Every successful finite check gives the corresponding zeta
enclosures. The rational box radii are preserved under casting. -/
theorem triangle_endpoints_of_em8 (h : ∀ i, TriangleEM8Test (triangleCenter i)) :
    TriangleEndpointData := by
  intro i
  obtain ⟨p, q, hp, hq, ht⟩ := h i
  have hl : (14 : ℝ) < triangleCenter i := by exact_mod_cast (centers_range i).1
  have hu : (triangleCenter i : ℝ) < 550 := by exact_mod_cast (centers_range i).2
  simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hp hq
  refine ⟨p, q, triangle_approx_of_em8 ?_ hp, triangle_approx_of_em8 ?_ hq, ht⟩
  · exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
  · exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩

/-- Under RH the cutoff-1024 finite checks and sine grid imply the
improved minimum, with no hypothesis about the zeros themselves. -/
theorem psi_6649_of_em8 (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x)
    (hz : ∀ i, TriangleEM8Test (triangleCenter i)) (hg : TriangleSineGrid) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin) (sincLogBound 6.649 (Real.log x)) := by
  exact psi_6649_of_endpoints hRH hx (triangle_endpoints_of_em8 hz) hg

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
