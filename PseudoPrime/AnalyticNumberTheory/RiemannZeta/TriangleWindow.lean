/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleDensity
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TriangleNodes

/-! # The triangular window under RH -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The chosen tilt has first moment t/(2π) in square-root units. -/
private theorem scale_product {x : ℝ} (hx : 0 < x) (t : ℝ) :
    triangleScale (Real.log x) t * Real.sqrt x = 3 * (t / (2 * Real.pi)) := by
  rw [triangleScale, Real.exp_half, Real.exp_log hx, ← div_div,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hx).ne', mul_div_assoc]

/-- At the million cutoff the product of the width and x already
exceeds the amount needed to absorb the primitive remainder. -/
private theorem scale_large {x t : ℝ} (hx : 1000000 ≤ x) (ht : 10 ≤ t) :
    100 ≤ triangleScale (Real.log x) t * x := by
  have hp : 0 < x := by linarith only [hx]
  have hs : 1000 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hk : 1 ≤ t / (2 * Real.pi) := by
    apply (le_div_iff₀ (mul_pos two_pos Real.pi_pos)).mpr
    linarith only [ht, Real.pi_lt_four]
  have he := mul_le_mul hk hs (by norm_num only) (one_pos.le.trans hk)
  have eq := congrArg (fun u ↦ u * Real.sqrt x) (scale_product hp t)
  rw [mul_assoc, ← sq, Real.sq_sqrt hp.le] at eq
  linarith only [he, eq]

/-- Substitute the scale into the normalized displacement estimate
and combine the two exponential factors. -/
private theorem scale_displacement {x t E Z b : ℝ} (hx : 0 < x)
    (hb : |b| = triangleScale (Real.log x) t)
    (he : |E| ≤ 2 + Real.exp (|b| / 6) * (x * (|b| * Real.exp (|b| / 2) / 3) + Real.sqrt x * |Z|)) :
    let a := triangleScale (Real.log x) t
    |E| / Real.sqrt x ≤
      t / (2 * Real.pi) * Real.exp (2 * a / 3) + Real.exp (a / 6) * |Z| +
        2 / Real.exp (Real.log x / 2) := by
  intro a
  have hs := Real.sqrt_pos.mpr hx
  have hm :
    x * (a * Real.exp (a / 2) / 3) = Real.sqrt x * (t / (2 * Real.pi)) * Real.exp (a / 2) := by
    calc
      _ = Real.sqrt x ^ 2 * (a * Real.exp (a / 2) / 3) := by rw [Real.sq_sqrt hx.le]
      _ = Real.sqrt x * (a * Real.sqrt x) * Real.exp (a / 2) / 3 := by ring
      _ = _ := by
        rw [show a * Real.sqrt x = _ from scale_product hx t]; ring
  rw [show |b| = a from hb, hm] at he
  rw [Real.exp_half (Real.log x), Real.exp_log hx, div_le_iff₀ hs, add_mul,
    div_mul_cancel₀ _ hs.ne', show 2 * a / 3 = a / 6 + a / 2 by ring, Real.exp_add]
  exact he.trans_eq (by ring)

/-- Under RH choose the sign of the logarithmic width from the sign
of the psi error. The integrated explicit formula then proves the raw
window estimate uniformly for all real x at least one million. -/
theorem triangle_raw_window (hRH : RiemannHypothesis) {x : ℝ} (hx : 1000000 ≤ x) :
    TriangleRawWindow x := by
  intro t ht hl a ha hs
  have hp : 0 < x := by linarith only [hx]
  have hL : 1 ≤ Real.log x := by linarith only [ht, hl]
  have hbig : 100 ≤ a * x := scale_large hx ht
  have hap : 0 < a := pos_of_mul_pos_left (by linarith only [hbig] : 0 < a * x) hp.le
  obtain ⟨b, hb, he⟩ : ∃ b : ℝ, |b| = a ∧ b * (Chebyshev.psi x - x) = |b| * |Chebyshev.psi x - x| :=
    by
    rcases le_total x (Chebyshev.psi x) with h | h
    · exact ⟨a, abs_of_pos hap, by rw [abs_of_pos hap, abs_of_nonneg (sub_nonneg.mpr h)]⟩
    · refine ⟨-a, by rw [abs_neg, abs_of_pos hap], ?_⟩
      rw [abs_neg, abs_of_pos hap, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  have hw := triangle_average hRH hL (hb.trans_le ha) (hb.symm ▸ hs)
  rw [Real.exp_half (Real.log x), Real.exp_log hp] at hw
  refine ⟨b, hb, scale_displacement (Z := ∑' ρ, triangleSigned (Real.log x) b ρ) hp hb ?_⟩
  apply triangle_normalize (hb.trans_le ha) hp (Real.sqrt_pos.mpr hp) (hb.symm ▸ hbig) he
  rw [sub_add_cancel]
  exact hw

/-- Under RH the finite box certificate alone suffices for the
improved minimum for every real x ≥ 101. -/
theorem psi_6649_of_certificate (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x) {n : ℕ}
    {l r u : Fin n → ℝ} (h : TriangleBoxes l r u) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin) (sincLogBound 6.649 (Real.log x)) := by
  exact psi_6649_of_boxes hRH hx (triangle_raw_window hRH) h

/-- Beyond log x = 760 the triangular bound needs no selected zeros.
Together with the finite lower interval this leaves only the central
range for the phase certificate. -/
theorem psi_6649_high (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x) (hl : 760 < Real.log x) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin) (sincLogBound 6.649 (Real.log x)) := by
  exact psi_6649_of_raw hRH hx (triangle_raw_window hRH) (fun _ h ↦ False.elim (not_le.mpr hl h))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
