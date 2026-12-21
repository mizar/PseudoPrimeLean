/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TrianglePhase
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TrianglePsi
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroHeadPhaseInterpolation

/-! # Reduction of the triangular phase condition to finite sine sums -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Replacing a critical-line denominator by its imaginary part costs
at most the inverse square of the ordinate for a conjugate pair. -/
private theorem phase_den_error {g : ℝ} (hg : 0 < g) (z : ℝ) :
    |2 * (Complex.exp (↑(g * z) * Complex.I) / (↑(1 / 2 : ℝ) + ↑g * Complex.I)).re -
          2 * Real.sin (g * z) / g| ≤
      1 / g ^ 2 := by
  let w := Complex.exp (↑(g * z) * Complex.I)
  let u := (g : ℂ) * Complex.I
  let v := ↑(1 / 2 : ℝ) + u
  have hu : ‖u‖ = g := by
    rw [show u = (g : ℂ) * Complex.I from rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hg, Complex.norm_I, mul_one]
  have hv : g ≤ ‖v‖ := by
    have h := Complex.abs_im_le_norm v
    simpa only [v, u, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
      Complex.ofReal_re, zero_add, mul_one, mul_zero, add_zero, abs_of_pos hg] using h
  have he : (w / u).re = Real.sin (g * z) / g := by
    rw [show u = (g : ℂ) * Complex.I from rfl, mul_comm, ← div_div, Complex.div_I]
    simp only [w, Complex.div_ofReal_re, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_sub, neg_neg, Complex.exp_ofReal_mul_I_im]
  have hu' := norm_pos_iff.mp (hu.symm ▸ hg : 0 < ‖u‖)
  have hv' := norm_pos_iff.mp (hg.trans_le hv)
  rw [mul_div_assoc, ← he, ← mul_sub, ← Complex.sub_re, abs_mul, abs_of_pos two_pos]
  apply (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) two_pos.le).trans
  change 2 * ‖w / v - w / u‖ ≤ _
  rw [div_sub_div _ _ hv' hu', mul_comm v w, ← mul_sub, norm_div, norm_mul, norm_mul, hu,
    show u - v = -↑(1 / 2 : ℝ) by
      dsimp only [v]; ring,
    norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos one_pos),
    Complex.norm_exp_ofReal_mul_I, ← mul_div_assoc, one_mul, mul_one_div, div_self two_ne_zero, sq]
  exact div_le_div_of_nonneg_left one_pos.le (mul_pos hg hg) (mul_le_mul_of_nonneg_right hv hg.le)

/-- Moving a sine term to the center of an ordinate box costs a
Lipschitz error and the variation of its reciprocal denominator. -/
private theorem sine_box_error {g r l z : ℝ} (hl : 0 < l) (hg : l ≤ g) (hr : l ≤ r)
    (hd : |g - r| ≤ 0.000001) (hz : |z| ≤ 761) :
    |2 * Real.sin (g * z) / g - 2 * Real.sin (r * z) / r| ≤
      0.000001 * (761 * (2 / l) + 2 * (1 / l ^ 2)) := by
  have hgp := hl.trans_le hg
  have hrp := hl.trans_le hr
  have h := Real.abs_sin_sub_sin_le (g * z) (r * z)
  rw [← sub_mul, abs_mul] at h
  have hs := h.trans (mul_le_mul hd hz (abs_nonneg _) (by norm_num only))
  have ht : |2 * (Real.sin (g * z) - Real.sin (r * z)) / g| ≤ 2 * (0.000001 * 761) / l := by
    rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hgp]
    exact div_le_div₀ (by norm_num only) (mul_le_mul_of_nonneg_left hs two_pos.le) hl hg
  have hi : |1 / g - 1 / r| ≤ 0.000001 / l ^ 2 := by
    rw [div_sub_div _ _ hgp.ne' hrp.ne', one_mul, mul_one, abs_div, abs_sub_comm,
      abs_of_pos (mul_pos hgp hrp), sq]
    exact div_le_div₀ (by norm_num only) hd (mul_pos hl hl) (mul_le_mul hg hr hl.le hgp.le)
  have hu := mul_le_mul (Real.abs_sin_le_one (r * z)) hi (abs_nonneg _) one_pos.le
  rw [← abs_mul, one_mul] at hu
  have hv := mul_le_mul_of_nonneg_left hu two_pos.le
  rw [← abs_of_pos (two_pos : (0 : ℝ) < 2), ← abs_mul] at hv
  simp only [abs_of_pos (two_pos : (0 : ℝ) < 2)] at hv
  apply
    le_trans _ (show 2 * (0.000001 * 761) / l + 2 * (0.000001 / l ^ 2) ≤ _ from le_of_eq (by ring))
  convert (abs_add_le _ _).trans (add_le_add ht hv) using 2
  ring

/-- A sine-sum bound at the centers of the boxes gives a phase
bound at the true ordinates, with both perturbations included. -/
theorem phase_box_le {n : ℕ} {g r l : Fin n → ℝ} (hl : ∀ i, 0 < l i) (hg : ∀ i, l i ≤ g i)
    (hr : ∀ i, l i ≤ r i) (hd : ∀ i, |g i - r i| ≤ 0.000001) (h1 : (∑ i, 2 / l i) ≤ 3.14)
    (h2 : (∑ i, 1 / (l i) ^ 2) ≤ 0.024) {z : ℝ} (hz : |z| ≤ 761)
    (he : |∑ i, 2 * Real.sin (r i * z) / r i| ≤ 0.885 + 0.00000001) :
    |zeroHeadPhase g z| ≤ 0.912 := by
  let f := fun i ↦
    2 * (Complex.exp (↑(g i * z) * Complex.I) / (↑(1 / 2 : ℝ) + ↑(g i) * Complex.I)).re
  have hi (i : Fin n) :
    |f i - 2 * Real.sin (r i * z) / r i| ≤
      1 / l i ^ 2 + 0.000001 * (761 * (2 / l i) + 2 * (1 / l i ^ 2)) := by
    apply (abs_sub_le _ (2 * Real.sin (g i * z) / g i) _).trans
    refine
      add_le_add ((phase_den_error ((hl i).trans_le (hg i)) z).trans ?_)
        (sine_box_error (hl i) (hg i) (hr i) (hd i) hz)
    exact
      div_le_div_of_nonneg_left one_pos.le (pow_pos (hl i) 2) (pow_le_pow_left₀ (hl i).le (hg i) 2)
  have ht :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hi i))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum _ _ 0.000001,
    Finset.sum_add_distrib, ← Finset.mul_sum _ _ 761, ←
    Finset.mul_sum _ (fun i ↦ 1 / l i ^ 2) 2] at ht
  rw [zeroHeadPhase, Complex.re_sum, Finset.mul_sum]
  change |∑ i, f i| ≤ _
  have hu :=
    abs_add_le ((∑ i, f i) - ∑ i, 2 * Real.sin (r i * z) / r i) (∑ i, 2 * Real.sin (r i * z) / r i)
  rw [sub_add_cancel] at hu
  linarith only [hu, ht, he, h1, h2]

/-- Linear interpolation at mesh 1/512 costs less than 0.089 by the
ordinate sum bound. At the right endpoint use the final node directly. -/
private theorem phase_nodes_le {n : ℕ} {g : Fin n → ℝ} (hp : ∀ i, 0 < g i)
    (hm : (∑ i, 2 * g i) ≤ 186000)
    (hn : ∀ j : ℕ, 6656 ≤ j → j ≤ 389632 → |zeroHeadPhase g (j / 512 : ℝ)| ≤ 0.912) (z : ℝ)
    (hl : 13 ≤ z) (hu : z ≤ 761) : |zeroHeadPhase g z| ≤ 1.001 := by
  have hcurv : 2 * ∑ i, |g i| ≤ 186000 := by
    simp_rw [fun i ↦ abs_of_pos (hp i), Finset.mul_sum]
    exact hm
  rcases hu.eq_or_lt with rfl | hu
  · have h := hn 389632 (by decide) le_rfl
    norm_num only at h
    linarith only [h]
  let j := Nat.floor (512 * z)
  have hj : 6656 ≤ j :=
    (Nat.le_floor
      (by
        norm_num only; linarith only [hl]))
  have hk : j < 389632 :=
    (Nat.floor_lt (by linarith only [hl])).mpr
      (by
        norm_num only
        linarith only [hu])
  have hv : z ∈ Set.Icc (j / 512 : ℝ) ((↑(j + 1 : ℕ) : ℝ) / 512) := by
    constructor
    · linarith only [Nat.floor_le (by linarith only [hl] : 0 ≤ 512 * z)]
    · rw [Nat.cast_add, Nat.cast_one]
      linarith only [Nat.lt_floor_add_one (512 * z)]
  have hab : (j / 512 : ℝ) < (↑(j + 1 : ℕ) : ℝ) / 512 := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith only
  have h :=
    phase_le_of_endpoint_bounds g hab (by norm_num only : (0 : ℝ) ≤ 186000) hcurv (hn j hj hk.le)
      (hn (j + 1) (hj.trans (Nat.le_succ _)) hk) hv
  rw [Nat.cast_add, Nat.cast_one] at h
  linarith only [h]

/-- Finite conditions for the phase estimate. The lower and upper
endpoints control reciprocal and direct sums respectively. The centers
enter only in the finite sine grid. -/
@[expose]
def TriangleBoxes {n : ℕ} (l r u : Fin n → ℝ) : Prop :=
  (∀ i, 0 < l i) ∧
    (∀ i, l i ≤ r i) ∧
    (∀ i, r i - l i ≤ 0.000001) ∧
    (∀ i, u i - r i ≤ 0.000001) ∧
    (∀ i j, i < j → u i < l j) ∧
    (∀ i, ∃ y ∈ Set.Icc (l i) (u i), riemannZeta (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) = 0) ∧
    3.13 ≤ (∑ i, 2 / u i) ∧
    (∑ i, 2 * u i) ≤ 186000 ∧
    (∑ i, 2 / l i) ≤ 3.14 ∧
    (∑ i, 1 / l i ^ 2) ≤ 0.024 ∧
    ∀ j : ℕ,
      6656 ≤ j → j ≤ 389632 → |∑ i, 2 * Real.sin (r i * (j / 512 : ℝ)) / r i| ≤ 0.885 + 0.00000001

/-- Choose a zero in each disjoint interval, transfer the sine grid to
the chosen zeros, and interpolate the phase on the full closed interval. -/
theorem triangle_phase_of_boxes {n : ℕ} {l r u : Fin n → ℝ} (h : TriangleBoxes l r u) :
    ∃ g : Fin n → ℝ, TrianglePhaseData g := by
  obtain ⟨hl, hr, ha, hb, hs, hz, hm, ht, h1, h2, he⟩ := h
  choose g hg hzero using hz
  have hp (i : Fin n) := (hl i).trans_le (hg i).1
  have hd (i : Fin n) : |g i - r i| ≤ 0.000001 := by
    exact abs_le.mpr ⟨by linarith only [ha i, (hg i).1], by linarith only [hb i, (hg i).2]⟩
  have hsum : (∑ i, 2 * g i) ≤ 186000 :=
    (Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hg i).2 two_pos.le)).trans ht
  refine
    ⟨g, fun i j hij ↦ (hg i).2.trans_lt ((hs i j hij).trans_le (hg j).1), hp, hzero,
      hm.trans (Finset.sum_le_sum (fun i _ ↦ div_le_div_of_nonneg_left two_pos.le (hp i) (hg i).2)),
      hsum, phase_nodes_le hp hsum ?_⟩
  intro j hj hk
  apply phase_box_le hl (fun i ↦ (hg i).1) hr hd h1 h2 _ (he j hj hk)
  have hcast : (j : ℝ) ≤ 389632 := by exact_mod_cast hk
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num only))]
  linarith only [hcast]

/-- Under RH the finite box certificate and the raw triangular explicit
formula suffice for the improved minimum on the entire half-line. -/
theorem psi_6649_of_boxes (hRH : RiemannHypothesis) {x : ℝ} (hx : 101 ≤ x)
    (hw : 1000000 ≤ x → TriangleRawWindow x) {n : ℕ} {l r u : Fin n → ℝ} (h : TriangleBoxes l r u) :
    |Chebyshev.psi x - x| / Real.sqrt x ≤
      min (leeNosalPsiLog (Real.log x) - psiOptimalMargin) (sincLogBound 6.649 (Real.log x)) := by
  exact psi_6649_of_raw hRH hx hw (fun _ _ ↦ ⟨n, triangle_phase_of_boxes h⟩)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
