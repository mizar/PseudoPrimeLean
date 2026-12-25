/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalHighCost

/-! # From the high survivor count to the backward Chebyshev bound -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The high survivor estimate counts integers coprime to the
cutoff primorial on (a,b]. Its right side includes the smoothing
extension and the full oscillatory allowance. -/
@[expose]
def HighSurvivors (L a b : ℝ) : Prop :=
  let z := highCutoff L
  let S := Real.exp (L / 2)
  let J := windowSelberg z
  (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, if (windowPrimorial z).Coprime n then (1 : ℝ) else 0) ≤
    (b - a + 2 * (0.003 * S)) / J + highOscillation L S J

/-- The normalized count is at most five for an interval of length
at most L times the central square root. Thus replacing L by the
endpoint logarithm costs at most the remaining 0.006. -/
private theorem high_log_cost {L S d η B : ℝ} (hl : 280 ≤ L) (hs : 500000 * L ^ 2 ≤ S)
    (hd : d ∈ Set.Icc 0 L) (he : 1 / 4 ≤ η) (hb : B ≤ L + L / S) :
    (d / (η * L) + 0.394 / L) * B ≤ d / η + 0.4 := by
  have hp : 0 < L := by linarith only [hl]
  have hS := lt_of_lt_of_le (mul_pos (by norm_num only) (sq_pos_of_pos hp)) hs
  have hj := mul_pos (by linarith only [he] : 0 < η) hp
  have hn :=
    add_nonneg (div_nonneg hd.1 hj.le) (div_nonneg (by norm_num only : (0 : ℝ) ≤ 0.394) hp.le)
  have ha : d / (η * L) ≤ 4 := by
    rw [div_le_iff₀ hj]
    linarith only [hd.2, mul_le_mul_of_nonneg_right he hp.le]
  have hc : d / (η * L) + 0.394 / L ≤ 5 := by
    have h₁ : 0.394 / L ≤ 1 := by
      rw [div_le_iff₀ hp]; linarith only [hl]
    linarith only [h₁, ha]
  have h₂ : 5 * (L / S) ≤ 0.006 := by
    rw [← mul_div_assoc, div_le_iff₀ hS]
    linarith only [hs, mul_le_mul_of_nonneg_right hl hp.le, hp]
  apply (mul_le_mul_of_nonneg_left hb hn).trans
  rw [mul_add, add_mul, div_mul_cancel₀ _ hp.ne', div_mul_eq_div_div d η L,
    div_mul_cancel₀ _ hp.ne']
  rw [div_mul_eq_div_div d η L] at hc
  linarith only [h₂, mul_le_mul_of_nonneg_right hc (div_nonneg hp.le hS.le)]

/-- The survivor estimate on an ordered interval implies the desired
normalized Chebyshev estimate. Prime powers with small bases are
charged separately before applying the endpoint logarithm. -/
theorem high_psi_interval {x a b : ℝ} (hx : 0 < x) (hl : 280 ≤ Real.log x) (hab : a ≤ b)
    (hb : 1 ≤ b) (hd : (b - a) / Real.sqrt x ≤ Real.log x)
    (hu : Real.log b ≤ Real.log x + Real.log x / Real.sqrt x)
    (hc : HighSurvivors (Real.log x) a b) :
    (Chebyshev.psi b - Chebyshev.psi a) / Real.sqrt x ≤
      (b - a) / Real.sqrt x / (2 / 7 + -9.5 / Real.log x) + 0.4 := by
  have hp := Real.sqrt_pos_of_pos hx
  have ht :=
    (add_le_add hc (le_refl (highCutoff (Real.log x) : ℝ))).trans
      (high_total_budget hl (sub_nonneg.mpr hab))
  rw [Real.exp_half, Real.exp_log hx] at ht
  have h := (window_psi_sifted hab hb _).trans (mul_le_mul_of_nonneg_right ht (Real.log_nonneg hb))
  apply (div_le_div_of_nonneg_right h hp.le).trans
  rw [mul_div_right_comm, add_div, div_right_comm (b - a), div_right_comm (0.394 * _),
    mul_div_cancel_right₀ _ hp.ne']
  exact
    high_log_cost hl (window_sqrt_lower hx (by linarith only [hl]))
      ⟨div_nonneg (sub_nonneg.mpr hab) hp.le, hd⟩ (high_eta_lower hl) hu

/-- On the negative side of the histogram the displacement is at
most L times the central square root. The support saves enough to
absorb the quadratic error in both orientations. -/
theorem high_window_length {x σ r : ℝ} (hx : 0 < x) (hl : 280 ≤ Real.log x) (hs : σ = 1 ∨ σ = -1)
    (hr : r ∈ Set.Icc (-0.624783 : ℝ) 1.375217) (hn : r < 0) :
    let W := Real.log x / (2 * Real.pi * 0.38)
    |windowPoint x W σ r - x| / Real.sqrt x ≤ Real.log x := by
  intro W
  have hL : 0 ≤ Real.log x := by linarith only [hl]
  have hw : 0 ≤ W := div_nonneg hL (mul_nonneg (mul_pos two_pos Real.pi_pos).le (by norm_num only))
  have ha : |σ| = 1 := by rcases hs with rfl | rfl <;> norm_num only
  have ht : W * |r| ≤ 0.625 * Real.log x := by
    rw [abs_of_neg hn]
    have hu : 1.376 * W ≤ Real.log x := window_width_le hL le_rfl
    linarith only [hu, hw, mul_le_mul_of_nonneg_left hr.1 hw]
  obtain ⟨hu, hd⟩ := window_budget (K := 0.38) (η := 1 / 4) hx (by linarith only [hl]) le_rfl le_rfl
  have he := window_displacement hx hw hs hr hu
  have hh := (abs_sub_abs_le_abs_sub _ _).trans he
  rw [abs_div, abs_mul, ha, one_mul, abs_of_pos (Real.sqrt_pos_of_pos hx), abs_mul,
    abs_of_nonneg hw] at hh
  change (1.376 * W) ^ 2 / Real.sqrt x + (1.376 * W) ^ 2 / Real.sqrt x / (1 / 4) ≤ 0.00001 at hd
  linarith only [ht, hh, hd, hl]

/-- A high interval has ordered endpoints, contains the center and
has length at most L times its square root. These conditions also
bound the two shifted endpoints of every smoothing slice. -/
@[expose]
def HighInterval (x a b : ℝ) : Prop :=
  a ≤ x ∧ x ≤ b ∧ b - a ≤ Real.log x * Real.sqrt x

/-- At log height at least 280, a survivor count on every high
interval gives the full backward sieve. Ordering the two endpoints
handles both signs with the same high count hypothesis. -/
theorem high_backward_of_count {x : ℝ} (hx : 0 < x) (hl : 280 ≤ Real.log x)
    (hc : ∀ a b, HighInterval x a b → HighSurvivors (Real.log x) a b) :
    BackwardSieve x (Real.log x / (2 * Real.pi * 0.38)) (2 / 7 + -9.5 / Real.log x) 0.4 := by
  intro σ hs r hr hn y
  have hx' : 1 ≤ x := (Real.log_nonneg_iff hx).mp (by linarith only [hl])
  have hd : |y - x| / Real.sqrt x ≤ Real.log x := high_window_length hx hl hs hr hn
  have hp := Real.sqrt_pos_of_pos hx
  obtain ⟨_, _, hu⟩ := window_sieve_range (K := 0.38) hx (by linarith only [hl]) le_rfl hs hr
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Chebyshev.psi_mono h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hd
    exact high_psi_interval hx hl h (hx'.trans h) hd hu (hc x y ⟨le_rfl, h, (div_le_iff₀ hp).mp hd⟩)
  · rw [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.psi_mono h)), abs_sub_comm y,
      abs_of_nonneg (sub_nonneg.mpr h)]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hd
    exact
      high_psi_interval hx hl h hx' hd
        (le_add_of_nonneg_right (div_nonneg (by linarith only [hl]) hp.le))
        (hc y x ⟨h, le_rfl, (div_le_iff₀ hp).mp hd⟩)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
