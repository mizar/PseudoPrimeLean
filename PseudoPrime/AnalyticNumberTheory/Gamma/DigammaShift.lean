/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Gamma.UniformDigamma

/-! # Digamma bounds after a natural shift -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.Gamma

/-- The digamma recurrence costs at most `1 / δ` at each of the first `n` points
when the points avoid the poles and their norms are at least `δ > 0`.
Sum the successive distances to handle both real and imaginary separation. -/
theorem norm_digamma_shift_le {z : ℂ} (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hpole : ∀ k < n, ∀ m : ℕ, z + (k : ℂ) ≠ -(m : ℂ)) (hsep : ∀ k < n, δ ≤ ‖z + (k : ℂ)‖) :
    ‖Complex.digamma (z + n) - Complex.digamma z‖ ≤ n / δ := by
  have hstep {k : ℕ} (hk : k < n) :
    dist (Complex.digamma (z + k)) (Complex.digamma (z + ((k + 1 : ℕ) : ℂ))) ≤ 1 / δ := by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Complex.digamma_apply_add_one _ (hpole k hk),
      dist_comm, dist_eq_norm, add_sub_cancel_left, norm_inv, inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one hδ (hsep k hk)
  have h :=
    dist_le_range_sum_of_dist_le (f := fun k ↦ Complex.digamma (z + k)) (d := fun _ ↦ 1 / δ) n hstep
  rw [dist_comm, dist_eq_norm, Nat.cast_zero, add_zero, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← mul_div_assoc, mul_one] at h
  exact h

/-- For nonzero imaginary part the same separation works at every shift.
This keeps the cost bounded when the shift grows proportionally to the height. -/
theorem norm_digamma_sub_shift_nat_le {z : ℂ} (n : ℕ) (hz : z.im ≠ 0) :
    ‖Complex.digamma (z + n) - Complex.digamma z‖ ≤ n / |z.im| := by
  apply norm_digamma_shift_le n (abs_pos.mpr hz)
  · intro k _ m he
    apply hz
    simpa only [Complex.add_im, Complex.natCast_im, add_zero, Complex.neg_im, neg_zero] using
      congrArg Complex.im he
  · intro k _
    simpa only [Complex.add_im, Complex.natCast_im, add_zero] using
      Complex.abs_im_le_norm (z + (k : ℂ))

/-- At height at least one half, a natural shift costs at most twice its size.
Apply the shifted difference estimate and the triangle inequality. -/
theorem norm_digamma_le_shift_nat_add {z : ℂ} (hz : (1 : ℝ) / 2 ≤ |z.im|) (m : ℕ) :
    ‖Complex.digamma z‖ ≤ ‖Complex.digamma (z + m)‖ + 2 * m := by
  have hi := (by norm_num only : (0 : ℝ) < 1 / 2).trans_le hz
  have hd := norm_digamma_sub_shift_nat_le m (abs_pos.mp hi)
  have hcost : (m : ℝ) / |z.im| ≤ 2 * m := by
    rw [div_le_iff₀ hi]
    nlinarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg m)]
  exact
    (norm_le_norm_add_norm_sub (Complex.digamma (z + m)) (Complex.digamma z)).trans
      (add_le_add_right (hd.trans hcost) _)

/-- Shift into the half-plane of real part at least one and use the uniform
digamma error there. The logarithmic term controls the height on a fixed strip. -/
theorem norm_digamma_strip_le_log {z : ℂ} {b : ℝ} (m : ℕ) (hm : 1 ≤ z.re + m) (hb : z.re ≤ b)
    (ht : 1 / 2 ≤ |z.im|) :
    ‖Complex.digamma z‖ ≤ Real.log (b + m + |z.im|) + Real.pi + digammaLogErrorBound + 2 * m := by
  have hr : 1 ≤ (z + m).re := by simpa only [Complex.add_re, Complex.natCast_re] using hm
  have hn := hr.trans (Complex.re_le_norm _)
  have hlen : ‖z + m‖ ≤ b + m + |z.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im (z + m)
    rw [abs_of_nonneg (zero_le_one.trans hr), Complex.add_re, Complex.natCast_re, Complex.add_im,
      Complex.natCast_im, add_zero] at h
    exact h.trans (add_le_add_left (add_le_add_left hb _) _)
  have hlog := Real.log_le_log (zero_lt_one.trans_le hn) hlen
  have h := norm_digamma_le_log_norm_add ((by norm_num only : (1 : ℝ) / 2 ≤ 1).trans hr) hn
  exact
    (norm_digamma_le_shift_nat_add ht m).trans
      (add_le_add_left (h.trans (add_le_add_left (add_le_add_left hlog _) _)) _)

/-- A fixed shift into the right half-plane gives a uniform linear bound on
the strip at heights at least one half. Majorize the logarithm by its argument. -/
theorem exists_norm_digamma_strip_le (a b : ℝ) (hab : a ≤ b) (m : ℕ) (hm : 1 ≤ a + m) :
    ∃ C : ℝ,
      0 ≤ C ∧
        ∀ z : ℂ,
          a ≤ z.re → z.re ≤ b → (1 : ℝ) / 2 ≤ |z.im| → ‖Complex.digamma z‖ ≤ C * (|z.im| + 1) := by
  let B := b + m + Real.pi + digammaLogErrorBound + 2 * m
  refine ⟨|B| + 1, add_nonneg (abs_nonneg _) zero_le_one, ?_⟩
  intro z ha hb ht
  have hs := hm.trans (add_le_add_left ha _)
  have hp : 0 < b + m + |z.im| := by linarith only [hm, hab, ht]
  have h := norm_digamma_strip_le_log m hs hb ht
  have hB := le_abs_self B
  unfold B at hB ⊢
  nlinarith only [h, hB, Real.log_le_sub_one_of_pos hp, mul_nonneg (abs_nonneg B) (abs_nonneg z.im)]

end PseudoPrime.AnalyticNumberTheory.Gamma
