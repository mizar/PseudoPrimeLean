/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.IntegerPhaseSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Fixed-point powers of a unit complex number -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- Multiply two pairs at integer scale `G` and round both coordinates down.
The result uses the same scale for the next fixed-point multiplication. -/
def roundedComplexMul (G : ℤ) (u v : ℤ × ℤ) : ℤ × ℤ :=
  ((u.1 * v.1 - u.2 * v.2) / G, (u.1 * v.2 + u.2 * v.1) / G)

private theorem abs_ediv_residual_le {G : ℤ} (hG : 0 < G) (a : ℤ) : |a - (a / G) * G| ≤ G := by
  rw [mul_comm (a / G), ← Int.emod_def, abs_of_nonneg (Int.emod_nonneg a hG.ne')]
  exact (Int.emod_lt_of_pos a hG).le

/-- At positive scale, the norm error of one rounded multiplication is at
most `2/G`. The two integer division remainders control the residual at
scale `G²`, independently of the signs of the input coordinates. -/
theorem rounded_complex_mul_error {G : ℤ} (hG : 0 < G) (u v : ℤ × ℤ) :
    ‖integerComplexPoint G u.1 u.2 * integerComplexPoint G v.1 v.2 -
          integerComplexPoint G (roundedComplexMul G u v).1 (roundedComplexMul G u v).2‖ ≤
      2 / (G : ℝ) := by
  rw [integer_point_mul_sub hG]
  have hr :=
    add_le_add (abs_ediv_residual_le hG (u.1 * v.1 - u.2 * v.2))
      (abs_ediv_residual_le hG (u.1 * v.2 + u.2 * v.1))
  have hb := integer_point_norm_le (mul_pos hG hG) hr
  have hGn : (G : ℝ) ≠ 0 := ((Int.cast_pos (R := ℝ)).mpr hG).ne'
  simpa only [roundedComplexMul, Int.cast_add, Int.cast_mul, ← two_mul (G : ℝ),
    mul_div_mul_right _ _ hGn] using hb

/-- Approximate the successive powers of a scaled integer pair. Start at
the exact representation of one and round every product at the same scale. -/
def roundedPhasePowers (G : ℤ) (v : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (G, 0)
  | n + 1 => roundedComplexMul G (roundedPhasePowers G v n) v

private theorem integer_point_self_zero {G : ℤ} (hG : 0 < G) : integerComplexPoint G G 0 = 1 := by
  have hGn : (G : ℝ) ≠ 0 := ((Int.cast_pos (R := ℝ)).mpr hG).ne'
  apply Complex.ext <;>
    simp only [integerComplexPoint, Complex.one_re, Complex.one_im, div_self hGn, Int.cast_zero,
      zero_div]

/-- For a unit complex number approximated to `2/G`, each fixed-point
power through `N` has norm error at most `8n/G`, provided `8N ≤ G`.
The induction bounds the approximate center by two, so unit rotation
accumulates only the local phase and rounding errors. -/
theorem rounded_phase_powers_error {G : ℤ} {z : ℂ} (hG : 0 < G) (hz : ‖z‖ = 1) (v : ℤ × ℤ)
    (hv : ‖z - integerComplexPoint G v.1 v.2‖ ≤ 2 / (G : ℝ)) {N : ℕ} (hN : 8 * (N : ℝ) ≤ G) {n : ℕ}
    (hn : n ≤ N) :
    ‖z ^ n - integerComplexPoint G (roundedPhasePowers G v n).1 (roundedPhasePowers G v n).2‖ ≤
      8 * (n : ℝ) / G := by
  have hGr : (0 : ℝ) < G := (Int.cast_pos (R := ℝ)).mpr hG
  induction n with
  | zero =>
    simp only [roundedPhasePowers, integer_point_self_zero hG, pow_zero, sub_self, norm_zero,
      Nat.cast_zero, mul_zero, zero_div, le_rfl]
  | succ n ih =>
    let p := roundedPhasePowers G v n
    let w := integerComplexPoint G p.1 p.2
    have hle : n ≤ N := (Nat.le_succ n).trans hn
    have he : ‖z ^ n - w‖ ≤ 8 * (n : ℝ) / G := ih hle
    have hsmall : 8 * (n : ℝ) / G ≤ 1 :=
      (div_le_iff₀ hGr).mpr
        (by
          simpa only [one_mul] using
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle)
                  (show (0 : ℝ) ≤ 8 from by norm_num only)).trans
              hN)
    have hw : ‖w‖ ≤ 2 := by
      have hb := norm_sub_rev w (z ^ n)
      calc
        ‖w‖ = ‖(w - z ^ n) + z ^ n‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - z ^ n‖ + ‖z ^ n‖ := norm_add_le _ _
        _ ≤ 2 := by
          rw [hb, Complex.norm_pow, hz, one_pow]; linarith only [he, hsmall]
    rw [pow_succ, roundedPhasePowers]
    have hs := unit_rotation_step hz hw he hv (rounded_complex_mul_error hG p v)
    refine hs.trans ?_
    rw [Nat.cast_succ]
    linarith only [show (0 : ℝ) ≤ 1 / G from div_nonneg zero_le_one hGr.le,
      show 8 * ((n : ℝ) + 1) / G = 8 * (n : ℝ) / G + 8 * (1 / G) by ring,
      show (2 : ℝ) / G = 2 * (1 / G) by ring]

private theorem weighted_projection_error {u w ρ : ℂ} {a b ε η : ℝ} (hu : ‖u‖ = 1) (hρ : ‖ρ‖ = 1)
    (hab : |a - b| ≤ ε) (huw : ‖u - w‖ ≤ η) : |a * (ρ * u).re - b * (ρ * w).re| ≤ ε + |b| * η := by
  have hn : ‖ρ * u‖ = 1 := by rw [Complex.norm_mul, hu, hρ, mul_one]
  have ht := (Complex.abs_re_le_norm (ρ * u)).trans hn.le
  have hd : |(ρ * u).re - (ρ * w).re| ≤ η := by
    rw [← Complex.sub_re, ← mul_sub]
    exact (Complex.abs_re_le_norm _).trans (by simpa only [Complex.norm_mul, hρ, one_mul] using huw)
  have he :
    a * (ρ * u).re - b * (ρ * w).re = (a - b) * (ρ * u).re + b * ((ρ * u).re - (ρ * w).re) := by
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact
    add_le_add ((mul_le_of_le_one_right (abs_nonneg _) ht).trans hab)
      (mul_le_mul_of_nonneg_left hd (abs_nonneg _))

/-- Round the weights to error `ε` and use rounded powers through `N`.
For any unit multiplier `ρ`, the real weighted sum then has error at most
one coefficient error per term plus `8N/G` times the total absolute
rounded weight. The multiplier handles the cosine and sine derivative rows. -/
theorem rounded_phase_sum_error {G : ℤ} {z ρ : ℂ} (hG : 0 < G) (hz : ‖z‖ = 1) (hρ : ‖ρ‖ = 1)
    (v : ℤ × ℤ) (hv : ‖z - integerComplexPoint G v.1 v.2‖ ≤ 2 / (G : ℝ)) {N : ℕ}
    (hN : 8 * (N : ℝ) ≤ G) (a b : ℕ → ℝ) {ε : ℝ} (hab : ∀ k ≤ N, |a k - b k| ≤ ε) :
    let w := fun k ↦ integerComplexPoint G (roundedPhasePowers G v k).1 (roundedPhasePowers G v k).2
    |(∑ k ∈ Finset.range (N + 1), a k * (ρ * z ^ k).re) -
          ∑ k ∈ Finset.range (N + 1), b k * (ρ * w k).re| ≤
      (N + 1 : ℕ) * ε + (∑ k ∈ Finset.range (N + 1), |b k|) * (8 * (N : ℝ) / G) := by
  dsimp only
  have hconst : (∑ _ ∈ Finset.range (N + 1), ε) = (N + 1 : ℕ) * ε := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← hconst, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hp := rounded_phase_powers_error hG hz v hv hN hle
  have hGr : (0 : ℝ) < G := (Int.cast_pos (R := ℝ)).mpr hG
  have hrate : 8 * (k : ℝ) / G ≤ 8 * (N : ℝ) / G :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (by norm_num only))
      hGr.le
  exact
    weighted_projection_error (by rw [Complex.norm_pow, hz, one_pow]) hρ (hab k hle)
      (hp.trans hrate)

/-- Compute the weighted sum of the first `n` projected powers and the
next phase at scale `G`. Each phase is reused for the current summand
and next multiplication. The accumulated sum has scale `G²`. -/
def roundedPhaseDot (G : ℤ) (v : ℤ × ℤ) (a : ℕ → ℤ) (project : ℤ × ℤ → ℤ) : ℕ → (ℤ × ℤ) × ℤ
  | 0 => ((G, 0), 0)
  | n + 1 =>
    let (phase, sum) := roundedPhaseDot G v a project n
    (roundedComplexMul G phase v, sum + a n * project phase)

private theorem rounded_phase_dot_phase (G : ℤ) (v : ℤ × ℤ) (a : ℕ → ℤ) (project : ℤ × ℤ → ℤ)
    (n : ℕ) : (roundedPhaseDot G v a project n).1 = roundedPhasePowers G v n := by
  induction n with
  | zero => rfl
  | succ n
    ih =>
    change
      roundedComplexMul G (roundedPhaseDot G v a project n).1 v =
        roundedComplexMul G (roundedPhasePowers G v n) v
    rw [ih]

/-- The one-pass integer implementation returns exactly the mathematical
sum of the projected rounded powers. This identity separates certificate
execution from the error bound on the corresponding analytic sum. -/
theorem rounded_phase_dot_eq (G : ℤ) (v : ℤ × ℤ) (a : ℕ → ℤ) (project : ℤ × ℤ → ℤ) (n : ℕ) :
    (roundedPhaseDot G v a project n).2 =
      ∑ k ∈ Finset.range n, a k * project (roundedPhasePowers G v k) := by
  induction n with
  | zero => rw [roundedPhaseDot, Finset.sum_range_zero]
  | succ n
    ih =>
    change
      (roundedPhaseDot G v a project n).2 + a n * project (roundedPhaseDot G v a project n).1 = _
    rw [ih, rounded_phase_dot_phase, Finset.sum_range_succ]

end PseudoPrime.Analysis
