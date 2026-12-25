/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalWindow
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSiftedPsi

/-! # The normalized medium Selberg error budget -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- From log height 43 the real cutoff exceeds twice the squared
logarithm. Propagate the cubic comparison starting at height forty. -/
private theorem medium_cutoff_lower {L : ℝ} (hl : 43 ≤ L) : 2 * L ^ 2 ≤ Real.exp (L / 4) := by
  have h :=
    exp_cube_from (L := L / 2) (k := 1) 10 (by norm_num only)
      (by
        norm_num only [Nat.cast_ofNat]; linarith only [hl])
      (by norm_num only) (by norm_num only)
  rw [show L / 2 / 2 = L / 4 by ring] at h
  linarith only [h, mul_le_mul_of_nonneg_right hl (sq_nonneg L), sq_nonneg L]

/-- After division by exp(L/2), the combined mass and excluded-base
charges are bounded by 231.54/L². This leaves room for the logarithm
of the actual upper endpoint. -/
private theorem medium_extra {L : ℝ} (hl : 43 ≤ L) :
    (231.04 * Real.exp (L / 2) / L ^ 2 + Real.exp (L / 4)) / Real.exp (L / 2) ≤ 231.54 / L ^ 2 := by
  have hp : 0 < L := by linarith only [hl]
  have he := Real.exp_pos (L / 2)
  have hq := mul_le_mul_of_nonneg_left (medium_cutoff_lower hl) (Real.exp_pos (L / 4)).le
  rw [← Real.exp_add, show L / 4 + L / 4 = L / 2 by ring] at hq
  rw [div_le_iff₀ he, div_mul_eq_mul_div, div_add' _ _ _ (sq_pos_of_pos hp).ne',
    div_le_div_iff_of_pos_right (sq_pos_of_pos hp)]
  linarith only [hq]

/-- If the normalized interval length is at most 2L and the
denominator coefficient is at least one quarter, the normalized
count bound is at most nine. -/
private theorem medium_count_le {L d η : ℝ} (hl : 43 ≤ L) (hd : d ≤ 2 * L) (he : 1 / 4 ≤ η) :
    d / (η * L) + 231.54 / L ^ 2 ≤ 9 := by
  have hp : 0 < L := by linarith only [hl]
  have ha : d / (η * L) ≤ 8 := by
    rw [div_le_iff₀ (mul_pos (by linarith only [he]) hp)]
    linarith only [hd, mul_le_mul_of_nonneg_right he hp.le]
  have hb : 231.54 / L ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (sq_pos_of_pos hp)]
    linarith only [pow_le_pow_left₀ (by norm_num only) hl 2]
  linarith only [ha, hb]

/-- At the central scale the endpoint logarithm can exceed L by
at most L/S. Multiplying by the normalized count costs less than
the unused 0.46/L when S dominates 500000 L². -/
private theorem medium_log_cost {L S d η B : ℝ} (hl : 43 ≤ L) (hs : 500000 * L ^ 2 ≤ S)
    (hd : d ∈ Set.Icc 0 (2 * L)) (he : 1 / 4 ≤ η) (hb : B ≤ L + L / S) :
    (d / (η * L) + 231.54 / L ^ 2) * B ≤ d / η + 232 / L := by
  have hp : 0 < L := by linarith only [hl]
  have hS : 0 < S := lt_of_lt_of_le (mul_pos (by norm_num only) (sq_pos_of_pos hp)) hs
  have hn :=
    add_nonneg (div_nonneg hd.1 (mul_nonneg (by linarith only [he] : 0 ≤ η) hp.le))
      (div_nonneg (by norm_num only : (0 : ℝ) ≤ 231.54) (sq_nonneg L))
  have h₁ : 9 * (L / S) ≤ 0.46 / L := by
    rw [← mul_div_assoc, div_le_div_iff₀ hS hp]
    linarith only [hs, sq_nonneg L]
  apply (mul_le_mul_of_nonneg_left hb hn).trans
  rw [mul_add, add_mul, div_mul_eq_div_div d η L, div_mul_cancel₀ _ hp.ne', sq,
    div_mul_eq_div_div (231.54 : ℝ) L L, div_mul_cancel₀ _ hp.ne']
  have h₂ := mul_le_mul_of_nonneg_right (medium_count_le hl hd.2 he) (div_nonneg hp.le hS.le)
  rw [sq, div_mul_eq_div_div d η L, div_mul_eq_div_div (231.54 : ℝ) L L] at h₂
  linarith only [h₁, h₂,
    show (231.54 : ℝ) / L + 0.46 / L = 232 / L by
      rw [← add_div]; norm_num only]

/-- The normalized Chebyshev increment on any interval with the
medium length and upper log constraints satisfies the required
232/L additive bound. The center x need not be an endpoint. -/
theorem medium_psi_normalized {x a b : ℝ} (hx : 0 < x) (hl : 43 ≤ Real.log x) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : 1 ≤ b) (hd : (b - a) / Real.sqrt x ≤ 2 * Real.log x)
    (hu : Real.log b ≤ Real.log x + Real.log x / Real.sqrt x) :
    (Chebyshev.psi b - Chebyshev.psi a) / Real.sqrt x ≤
      (b - a) / Real.sqrt x / (1 / 4 + 0.5 / Real.log x) + 232 / Real.log x := by
  have hp := Real.sqrt_pos_of_pos hx
  have ht := medium_extra hl
  rw [Real.exp_half, Real.exp_log hx] at ht
  have he : 1 / 4 ≤ 1 / 4 + 0.5 / Real.log x :=
    le_add_of_nonneg_right (div_nonneg (by norm_num only) (by linarith only [hl]))
  have h := medium_psi_interval hl ha hab hb
  rw [Real.exp_half, Real.exp_log hx] at h
  apply (div_le_div_of_nonneg_right h hp.le).trans
  rw [mul_div_right_comm, add_assoc, add_div, div_right_comm (b - a)]
  apply (mul_le_mul_of_nonneg_right (add_le_add le_rfl ht) (Real.log_nonneg hb)).trans
  exact
    medium_log_cost hl (window_sqrt_lower hx hl) ⟨div_nonneg (sub_nonneg.mpr hab) hp.le, hd⟩ he hu

/-- The window displacement estimate and the support put both
orientations within the length and upper log bounds used by the
normalized sieve. The linearization error is at most one here. -/
theorem window_sieve_range {x K σ r : ℝ} (hx : 0 < x) (hl : 43 ≤ Real.log x) (hk : 0.38 ≤ K)
    (hs : σ = 1 ∨ σ = -1) (hr : r ∈ Set.Icc (-0.624783 : ℝ) 1.375217) :
    let W := Real.log x / (2 * Real.pi * K)
    let y := windowPoint x W σ r
    0 < y ∧
      |y - x| / Real.sqrt x ≤ 2 * Real.log x ∧
      Real.log y ≤ Real.log x + Real.log x / Real.sqrt x := by
  intro W y
  have hL : 0 ≤ Real.log x := by linarith only [hl]
  have hw : 0 ≤ W :=
    div_nonneg hL (mul_nonneg (mul_pos two_pos Real.pi_pos).le (by linarith only [hk]))
  have ha : |σ| = 1 := by rcases hs with rfl | rfl <;> norm_num only
  have hr' : |r| ≤ 1.376 := abs_le.mpr (by constructor <;> linarith only [hr.1, hr.2])
  have ht : W * |r| ≤ Real.log x := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hr' hw).trans (window_width_le hL hk)
  have hp := Real.sqrt_pos_of_pos hx
  obtain ⟨hu, hd⟩ := window_budget (η := 1 / 4) hx hl hk le_rfl
  have he := window_displacement hx hw hs hr hu
  have hh := (abs_sub_abs_le_abs_sub _ _).trans he
  rw [abs_div, abs_mul, ha, one_mul, abs_of_pos hp, abs_mul, abs_of_nonneg hw] at hh
  refine ⟨mul_pos hx (Real.exp_pos _), ?_, ?_⟩
  · change |windowPoint x W σ r - x| / Real.sqrt x ≤ _
    change (1.376 * W) ^ 2 / Real.sqrt x + (1.376 * W) ^ 2 / Real.sqrt x / (1 / 4) ≤ 0.00001 at hd
    linarith only [ht, hh, hd, hl]
  · unfold y windowPoint
    rw [Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp]
    apply add_le_add le_rfl
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, ha, one_mul, abs_of_nonneg (div_nonneg hw hp.le), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ht hp.le

/-- For the medium scale and all log heights from 43 on, the
Selberg interval estimate proves the full backward sieve contract.
Choose the larger endpoint as b without changing the absolute length. -/
theorem medium_backward_sieve {x : ℝ} (hx : 0 < x) (hl : 43 ≤ Real.log x) :
    BackwardSieve x (Real.log x / (2 * Real.pi * 0.4)) (1 / 4 + 0.5 / Real.log x)
      (232 / Real.log x) := by
  intro σ hs r hr _ y
  have hx' : 1 ≤ x := (Real.log_nonneg_iff hx).mp (by linarith only [hl])
  obtain ⟨hy, hd, hu⟩ := window_sieve_range (K := 0.4) hx hl (by norm_num only) hs hr
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Chebyshev.psi_mono h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hd
    exact medium_psi_normalized hx hl hx.le h (hx'.trans h) hd hu
  · rw [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.psi_mono h)), abs_sub_comm y,
      abs_of_nonneg (sub_nonneg.mpr h)]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hd
    exact
      medium_psi_normalized hx hl hy.le h hx' hd
        (le_add_of_nonneg_right (div_nonneg (by linarith only [hl]) (Real.sqrt_nonneg x)))

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
