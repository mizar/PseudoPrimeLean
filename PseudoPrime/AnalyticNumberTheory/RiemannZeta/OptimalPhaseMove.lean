/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalPhaseMesh

/-! # Moving a phase sum from centers to certified zeros -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The character with argument t has derivative of norm one.
The mean value bound is independent of the order of the endpoints. -/
private theorem phase_character_le (s t : ℝ) :
    ‖Complex.exp (↑s * Complex.I) - Complex.exp (↑t * Complex.I)‖ ≤ |s - t| := by
  let f := fun r : ℝ ↦ Complex.exp (↑r * Complex.I)
  have hf (r : ℝ) : HasDerivAt f (f r * Complex.I) r := by
    have he := ((hasDerivAt_id' r).ofReal_comp.mul_const Complex.I).cexp
    rw [Complex.ofReal_one, one_mul] at he
    exact he
  have he :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun r _ ↦ (hf r).hasDerivWithinAt)
      (fun r _ ↦
        show ‖f r * Complex.I‖ ≤ 1 by
          rw [norm_mul, Complex.norm_I, mul_one]
          exact (Complex.norm_exp_ofReal_mul_I r).le)
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ t) (Set.mem_univ s)
  rwa [one_mul, Real.norm_eq_abs] at he

/-- The norm of the critical-line denominator dominates its
positive imaginary part. -/
private theorem phase_den_le (r : ℝ) : r ≤ ‖(↑(1 / 2 : ℝ) : ℂ) + r * Complex.I‖ := by
  have ht := Complex.abs_im_le_norm ((↑(1 / 2 : ℝ) : ℂ) + r * Complex.I)
  rw [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at ht
  exact (le_abs_self _).trans ht

/-- Moving the ordinate changes the numerator by at most the
height times the displacement. The denominator costs at most one
further displacement before dividing by the lower ordinate. -/
theorem phase_wave_move {r g l : ℝ} (hr : 14 ≤ r) (hl : 0 < l) (hg : l ≤ g) (v : ℝ) :
    ‖phaseWave g v - phaseWave r v‖ ≤ |g - r| * (|v| + 1) / l := by
  let D := fun t : ℝ ↦ (↑(1 / 2 : ℝ) : ℂ) + t * Complex.I
  have hp : 0 < ‖D g‖ := (hl.trans_le hg).trans_le (phase_den_le _)
  have ht : 1 ≤ ‖D r‖ := (by linarith only [hr] : 1 ≤ r).trans (phase_den_le _)
  have hw : ‖phaseWave r v‖ ≤ 1 := by
    rw [phaseWave, norm_div, Complex.norm_exp_ofReal_mul_I]
    exact one_div_le_one_div_of_le zero_lt_one ht |>.trans_eq (one_div_one)
  have he :
    (phaseWave g v - phaseWave r v) * D g =
      (Complex.exp (↑(g * v) * Complex.I) - Complex.exp (↑(r * v) * Complex.I)) -
        phaseWave r v * (↑(g - r) * Complex.I) := by
    have hn : D g - D r = ↑(g - r) * Complex.I := by
      rw [Complex.ofReal_sub, sub_mul]
      dsimp only [D]
      ring
    rw [← hn, sub_mul, mul_sub,
      show phaseWave g v * D g = _ from div_mul_cancel₀ _ (norm_pos_iff.mp hp),
      show phaseWave r v * D r = _ from
        div_mul_cancel₀ _ (norm_pos_iff.mp (zero_lt_one.trans_le ht))]
    ring
  apply (le_div_iff₀ hl).mpr
  apply (mul_le_mul_of_nonneg_left (hg.trans (phase_den_le g)) (norm_nonneg _)).trans
  rw [← norm_mul, he]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_add,
    mul_one]
  refine add_le_add ((phase_character_le _ _).trans_eq ?_) (mul_le_of_le_one_left (abs_nonneg _) hw)
  rw [← sub_mul, abs_mul]

/-- Transfer a bound at the rounded centers to actual ordinates.
Only the total mass of the lower endpoints enters the error, so no
extra sum over inverse squares is needed. -/
theorem phase_centers_move {n : ℕ} {g r l : Fin n → ℝ} {G v : ℝ} (hr : ∀ i, 14 ≤ r i)
    (hl : ∀ i, 0 < l i) (hg : ∀ i, l i ≤ g i) (hd : ∀ i, |g i - r i| ≤ 0.000001)
    (hm : (∑ i, 2 / l i) ≤ G) :
    |zeroHeadPhase g v - zeroHeadPhase r v| ≤ 0.000001 * (|v| + 1) * G := by
  let f := fun t ↦ 2 * (phaseWave t v).re
  have hi (i : Fin n) : |f (g i) - f (r i)| ≤ 0.000001 * (|v| + 1) * (2 / l i) := by
    dsimp only [f]
    rw [← mul_sub, ← Complex.sub_re, abs_mul, abs_of_pos two_pos]
    apply
      (mul_le_mul_of_nonneg_left
          ((Complex.abs_re_le_norm _).trans (phase_wave_move (hr i) (hl i) (hg i) v))
          zero_le_two).trans
    rw [← mul_div_assoc, ← mul_div_assoc, mul_comm _ (2 : ℝ)]
    exact
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hd i) (add_nonneg (abs_nonneg _) zero_le_one)) zero_le_two)
        (hl i).le
  have ht :=
    (Finset.abs_sum_le_sum_abs (fun i ↦ f (g i) - f (r i)) Finset.univ).trans
      (Finset.sum_le_sum fun i _ ↦ hi i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum _ _ (0.000001 * (|v| + 1))] at ht
  simp only [zeroHeadPhase, Complex.re_sum, Finset.mul_sum]
  exact
    ht.trans
      (mul_le_mul_of_nonneg_left hm
        (mul_nonneg (by norm_num only) (add_nonneg (abs_nonneg _) zero_le_one)))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
