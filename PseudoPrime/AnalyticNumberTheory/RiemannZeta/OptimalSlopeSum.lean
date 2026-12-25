/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSlopeCoeff

/-! # Telescoping monotone phase differences -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A difference of coefficients is purely imaginary. For decreasing
increments its norm is exactly the increase in half cotangent. -/
private theorem slope_change {ρ x y : ℝ} (hr : 0 < ρ) (hx : x ∈ Set.Icc ρ (1 - ρ))
    (hy : y ∈ Set.Icc ρ (1 - ρ)) (h : y ≤ x) :
    ‖slopeCoeff y - slopeCoeff x‖ = slopeCot y - slopeCot x := by
  unfold slopeCoeff
  rw [sub_sub_sub_cancel_left, ← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (slope_cot_anti hr hy hx h))]

/-- After removing the moving right endpoint, the increment of
the partial sum is just a coefficient difference times a unit phase. -/
private theorem slope_step {ρ x : ℝ} (hr : 0 < ρ) (hx : x ∈ Set.Icc ρ (1 - ρ)) (y : ℝ) (S z z' : ℂ)
    (he : z' = sievePhase 1 (-x) * z) :
    S + z' - (1 - slopeCoeff y) * z' =
      S - (1 - slopeCoeff x) * z + (slopeCoeff y - slopeCoeff x) * z' := by
  have h : slopeCoeff x * z' = (slopeCoeff x - 1) * z := by
    rw [he, ← mul_assoc, slope_coeff_phase hr hx]
  linear_combination h

/-- Keep the final endpoint separate while summing. The bound
increases by exactly the variation of the half cotangent. -/
private theorem slope_prefix {a b : ℕ} {ρ : ℝ} (hr : 0 < ρ) (hab : a ≤ b) (z : ℕ → ℂ) (x : ℕ → ℝ)
    (hz : ∀ m, a ≤ m → m ≤ b → ‖z m‖ = 1) (hx : ∀ m, a ≤ m → m ≤ b → x m ∈ Set.Icc ρ (1 - ρ))
    (he : ∀ m, a ≤ m → m < b → x (m + 1) ≤ x m ∧ z (m + 1) = sievePhase 1 (-x m) * z m) :
    ‖(∑ m ∈ Finset.Icc a b, z m) - (1 - slopeCoeff (x b)) * z b‖ ≤
      2 * (1 / (4 * ρ)) + slopeCot (x b) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, sub_mul, one_mul, sub_sub_cancel, norm_mul,
      hz a le_rfl le_rfl, mul_one]
    obtain ⟨h, _, h'⟩ := slope_coeff_bounds hr (hx a le_rfl le_rfl)
    linarith only [h, (abs_le.mp h').1]
  | succ b h ih =>
    have hb := Nat.le_succ b
    have hi :=
      ih (fun m l u ↦ hz m l (u.trans hb)) (fun m l u ↦ hx m l (u.trans hb))
        (fun m l u ↦ he m l (u.trans_le hb))
    obtain ⟨hm, ht⟩ := he b h (Nat.lt_succ_self _)
    have h₁ := hx b h hb
    have h₂ := hx (b + 1) (h.trans hb) le_rfl
    rw [Finset.sum_Icc_succ_top (h.trans hb), slope_step hr h₁ _ _ _ _ ht]
    apply (norm_add_le _ _).trans
    rw [norm_mul, hz _ (h.trans hb) le_rfl, mul_one, slope_change hr h₁ h₂ hm]
    linarith only [hi]

/-- A monotone sequence of successive negative phase increments
separated from integers by ρ gives a sum of norm at most 1/ρ.
At the last index use the artificial increment ρ, so the same
argument covers a singleton interval. -/
theorem monotone_phase_sum {a b : ℕ} {ρ : ℝ} (hr : 0 < ρ) (hl : ρ ≤ 1 / 2) (hab : a ≤ b) (z : ℕ → ℂ)
    (x : ℕ → ℝ) (hz : ∀ m, a ≤ m → m ≤ b → ‖z m‖ = 1)
    (hx : ∀ m, a ≤ m → m < b → x m ∈ Set.Icc ρ (1 - ρ))
    (hm : ∀ m, a ≤ m → m + 1 < b → x (m + 1) ≤ x m)
    (he : ∀ m, a ≤ m → m < b → z (m + 1) = sievePhase 1 (-x m) * z m) :
    ‖∑ m ∈ Finset.Icc a b, z m‖ ≤ 1 / ρ := by
  let y := fun m ↦ if m < b then x m else ρ
  have hy : ∀ m, a ≤ m → m ≤ b → y m ∈ Set.Icc ρ (1 - ρ) := by
    intro m l _
    unfold y
    split
    · exact hx m l ‹m < b›
    · exact ⟨le_rfl, by linarith only [hl]⟩
  have hi :=
    slope_prefix hr hab z y hz hy
      (by
        intro m l u
        unfold y
        rw [ite_eq_left u]
        refine ⟨?_, he m l u⟩
        split
        · exact hm m l ‹m + 1 < b›
        · exact (hx m l u).1)
  obtain ⟨_, hn, ht⟩ := slope_coeff_bounds hr (hy b hab le_rfl)
  apply (norm_le_norm_sub_add _ ((1 - slopeCoeff (y b)) * z b)).trans
  rw [norm_mul, hz b hab le_rfl, mul_one]
  have h : 1 / ρ = 4 * (1 / (4 * ρ)) := by
    rw [div_mul_eq_div_div, ← mul_div_assoc, mul_one_div_cancel (by norm_num only : (4 : ℝ) ≠ 0)]
  linarith only [hi, hn, (abs_le.mp ht).2, h]

/-- A successive phase difference may be shifted by any natural
integer k before applying the first difference estimate. -/
theorem sieve_phase_step (x y : ℝ) (k : ℕ) :
    sievePhase 1 y = sievePhase 1 (-(x - y - k)) * sievePhase 1 x := by
  simp only [sievePhase, Int.cast_one, mul_one, ← Complex.exp_add, Complex.ofReal_neg,
    Complex.ofReal_sub, Complex.ofReal_natCast]
  rw [show
      2 * (Real.pi : ℂ) * Complex.I * -(↑x - ↑y - ↑k) + 2 * Real.pi * Complex.I * ↑x =
        k * (2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I * ↑y
      by ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
