/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalModePrimitive

/-! # Three estimates for a common frequency block -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Bound one forward difference by the interval length times
the uniform derivative bound. Only the real height varies. -/
private theorem mode_step_le {f g : ℝ → ℂ} (hf : ∀ y, HasDerivAt f (g y) y) {u v C : ℝ} (hu : u ≤ v)
    (h : ∀ y ∈ Set.Icc u v, ‖g y‖ ≤ C) : ‖f v - f u‖ ≤ C * (v - u) := by
  have he :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun y _ ↦ (hf y).hasDerivWithinAt) h
      (convex_Icc u v) (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu)] at he
  exact he

/-- Translation and subtraction commute with differentiation of
each primitive, leaving the same step on the derivative. -/
private theorem mode_step_deriv {f g : ℝ → ℂ} (hf : ∀ y, HasDerivAt f (g y) y) (B y : ℝ) :
    HasDerivAt (fun t ↦ f (t + B) - f t) (g (y + B) - g y) y := by
  have he := (hf (y + B)).scomp y ((hasDerivAt_id' y).add_const B)
  rw [one_smul] at he
  exact he.sub (hf y)

/-- The two unit averages of the first primitive are controlled
by its supremum on the entire shifted interval. -/
private theorem mode_difference_le {f g h : ℝ → ℂ} (hf : ∀ y, HasDerivAt f (g y) y)
    (hg : ∀ y, HasDerivAt g (h y) y) {u B C : ℝ} (hb : 0 ≤ B)
    (he : ∀ y ∈ Set.Icc u (u + 2 * B), ‖h y‖ ≤ C) : ‖modeDifference B f u‖ ≤ C * B ^ 2 := by
  have ht (y : ℝ) (hy : y ∈ Set.Icc u (u + B)) : ‖g (y + B) - g y‖ ≤ C * B := by
    have hv :=
      mode_step_le hg (le_add_of_nonneg_right hb : y ≤ y + B) (C := C)
        (fun t ht ↦ he t ⟨hy.1.trans ht.1, by linarith only [ht.2, hy.2]⟩)
    rwa [add_sub_cancel_left] at hv
  have hv := mode_step_le (mode_step_deriv hf B) (le_add_of_nonneg_right hb) ht
  rw [add_sub_cancel_left, add_assoc, ← two_mul, mul_assoc, ← sq] at hv
  rw [modeDifference,
    show ∀ a b c : ℂ, a - 2 * b + c = a - b - (b - c)
      by
      intro a b c
      ring]
  exact hv

/-- Keep both endpoints together. Taking the difference of the
first primitives before smoothing saves the length v-u at low frequency. -/
theorem mode_joint_le {F : ℕ → ℝ → ℂ} (hF : ∀ k y, HasDerivAt (F (k + 1)) (F k y) y) {u v B C : ℝ}
    (hu : u ≤ v) (hb : 0 ≤ B) (h : ∀ y ∈ Set.Icc u (v + 2 * B), ‖F 0 y‖ ≤ C) :
    ‖modeDifference B (F 3) v - modeDifference B (F 3) u‖ ≤ C * (v - u) * B ^ 2 := by
  have he (y : ℝ) (hy : y ∈ Set.Icc u (u + 2 * B)) : ‖F 1 (y + (v - u)) - F 1 y‖ ≤ C * (v - u) := by
    have ht :=
      mode_step_le (hF 0) (le_add_of_nonneg_right (sub_nonneg.mpr hu) : y ≤ y + (v - u)) (C := C)
        (fun t ht ↦ h t ⟨hy.1.trans ht.1, by linarith only [ht.2, hy.2]⟩)
    rwa [add_sub_cancel_left] at ht
  have ht :=
    mode_difference_le (mode_step_deriv (hF 2) (v - u)) (mode_step_deriv (hF 1) (v - u)) hb he
  rw [modeDifference, add_right_comm u (2 * B), add_right_comm u B, add_sub_cancel u v] at ht
  convert ht using 2
  unfold modeDifference
  ring

/-- Treating both endpoints separately costs twice the uniform
bound on the first primitive. -/
theorem mode_separate_le {F : ℕ → ℝ → ℂ} (hF : ∀ k y, HasDerivAt (F (k + 1)) (F k y) y)
    {u v B C : ℝ} (hu : u ≤ v) (hb : 0 ≤ B) (h : ∀ y ∈ Set.Icc u (v + 2 * B), ‖F 1 y‖ ≤ C) :
    ‖modeDifference B (F 3) v - modeDifference B (F 3) u‖ ≤ 2 * C * B ^ 2 := by
  rw [mul_assoc, two_mul]
  exact
    (norm_sub_le _ _).trans
      (add_le_add (mode_difference_le (hF 2) (hF 1) hb fun y hy ↦ h y ⟨hu.trans hy.1, hy.2⟩)
        (mode_difference_le (hF 2) (hF 1) hb fun y hy ↦
          h y ⟨hy.1, hy.2.trans (add_le_add_left hu _)⟩))

/-- With no derivatives, the coefficients 1,-2,1 cost four times
the supremum at each endpoint. This retains cubic frequency decay. -/
theorem mode_cubic_le {f : ℝ → ℂ} {u v B C : ℝ} (hu : u ≤ v) (hb : 0 ≤ B)
    (h : ∀ y ∈ Set.Icc u (v + 2 * B), ‖f y‖ ≤ C) :
    ‖modeDifference B f v - modeDifference B f u‖ ≤ 8 * C := by
  have he (y : ℝ) (hy : y ∈ Set.Icc u v) : ‖modeDifference B f y‖ ≤ 4 * C := by
    have ht :=
      (norm_add_le (f (y + 2 * B) - 2 * f (y + B)) (f y)).trans
        (add_le_add_left (norm_sub_le _ _) _)
    rw [norm_mul, Complex.norm_ofNat] at ht
    apply ht.trans
    have hv (t : ℝ) (hl : 0 ≤ t) (hr : t ≤ 2 * B) :=
      h (y + t) ⟨hy.1.trans (le_add_of_nonneg_right hl), add_le_add hy.2 hr⟩
    have hz := hv 0 le_rfl (mul_nonneg zero_le_two hb)
    rw [add_zero] at hz
    linarith only [hz, hv B hb (by linarith only [hb]), hv (2 * B) (by linarith only [hb]) le_rfl]
  exact
    (norm_sub_le _ _).trans
      ((add_le_add (he v ⟨hu, le_rfl⟩) (he u ⟨le_rfl, hu⟩)).trans (by linarith only))

/-- Taking a second difference commutes with a finite weighted sum,
so the height can be shared by every frequency and modulus. -/
private theorem mode_sum_difference {ι : Type*} (s : Finset ι) (w : ι → ℂ) (f : ι → ℝ → ℂ)
    (B y : ℝ) :
    (∑ i ∈ s, w i * modeDifference B (f i) y) =
      modeDifference B (fun t ↦ ∑ i ∈ s, w i * f i t) y := by
  simp only [modeDifference, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- A single finite block satisfies all three bounds simultaneously.
C₀, C₁ and C₃ control the weighted primitives on the common height range.
The minimum is taken before summing blocks with different moduli. -/
theorem mode_block_min {ι : Type*} {s : Finset ι} (w : ι → ℂ) (q : ι → ℕ) (n : ι → ℤ)
    (hq : ∀ i ∈ s, 0 < q i) (hn : ∀ i ∈ s, n i ≠ 0) {a b B : ℝ} (hu : a - 2 * B ≤ b) (hb : 0 < B)
    (C : ℕ → ℝ)
    (hc :
      ∀ k ∈ ({0, 1, 3} : Finset ℕ),
        ∀ y ∈ Set.Icc (a - 2 * B) (b + 2 * B),
          ‖∑ i ∈ s, w i * modePrimitive k (q i) (n i) y‖ ≤ C k) :
    ‖∑ i ∈ s, w i * remainderMode a b B (q i) (n i)‖ ≤
      min (C 0 * (b - a + 2 * B)) (min (2 * C 1) (8 * C 3 / B ^ 2)) := by
  let F := fun (k : ℕ) (y : ℝ) ↦ ∑ i ∈ s, w i * modePrimitive k (q i) (n i) y
  have hf : ∀ k y, HasDerivAt (F (k + 1)) (F k y) y := mode_sum_deriv w q n hq hn
  rw [Finset.sum_congr rfl
      (fun i hi ↦ congrArg (w i * ·) (remainder_mode_primitive (hq i hi) (n i) a b B))]
  simp only [← mul_div_assoc, mul_sub, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [mode_sum_difference, mode_sum_difference, norm_div, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hb, show b - a + 2 * B = b - (a - 2 * B) by ring]
  have hp := sq_pos_of_pos hb
  exact
    le_min ((div_le_iff₀ hp).mpr (mode_joint_le hf hu hb.le (hc 0 (by decide))))
      (le_min ((div_le_iff₀ hp).mpr (mode_separate_le hf hu hb.le (hc 1 (by decide))))
        (div_le_div_of_nonneg_right (mode_cubic_le hu hb.le (hc 3 (by decide))) hp.le))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
