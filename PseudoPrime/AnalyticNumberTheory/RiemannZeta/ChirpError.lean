/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.MeshChirp

/-! # Error propagation for the packed chirp transform -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Multiplication by a proposed rotation costs the input error times
its norm, plus the true amplitude times the rotation error. -/
private theorem chirp_mul_error (p x q z : ℂ) :
    ‖p * q - x * z‖ ≤ ‖p - x‖ * ‖q‖ + ‖x‖ * ‖q - z‖ := by
  rw [show p * q - x * z = (p - x) * q + x * (q - z) by ring]
  simpa only [norm_mul] using norm_add_le ((p - x) * q) (x * (q - z))

/-- At unit roundoff u ≤ 1, a proposed unit rotation has norm at most two.
This also bounds the effect of errors already present in the input. -/
private theorem rotate_error (p x q z : ℂ) {u : ℝ} (hu : u ≤ 1) (hz : ‖z‖ = 1) (hq : ‖q - z‖ ≤ u) :
    ‖p * q - x * z‖ ≤ ‖p - x‖ * 2 + ‖x‖ * u := by
  have h : ‖q‖ ≤ 2 := by linarith only [norm_le_norm_sub_add q z, hz, hq, hu]
  exact
    (chirp_mul_error p x q z).trans
      (add_le_add (mul_le_mul_of_nonneg_left h (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hq (norm_nonneg _)))

/-- A cyclic convolution with approximate rotations uses the sum of the
input errors. Each input occurs once, irrespective of the output index. -/
private theorem chirp_sum_error (p x q : Fin 4096 → ℂ) (k : Fin 4096) {u : ℝ} (hu : u ≤ 1)
    (hq : ∀ j, ‖q j - (meshChirp j.val)⁻¹‖ ≤ u) :
    ‖(∑ i, p i * q (k - i)) - ∑ i, x i * (meshChirp (k - i).val)⁻¹‖ ≤
      (∑ i, ‖p i - x i‖) * 2 + (∑ i, ‖x i‖) * u := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact rotate_error _ _ _ _ hu (by rw [norm_inv, norm_meshChirp, inv_one]) (hq _)

/-- The exact convolution before the final rotation has norm bounded by
the input mass, because every reciprocal chirp has unit norm. -/
private theorem chirp_sum_norm (x : Fin 4096 → ℂ) (k : Fin 4096) :
    ‖∑ i, x i * (meshChirp (k - i).val)⁻¹‖ ≤ ∑ i, ‖x i‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, norm_inv, norm_meshChirp, inv_one, mul_one]

/-- Suppose p approximates the chirped inputs in total norm by e, the
input mass is at most M, and the two rotations have error at most u ≤ 1.
Then the computed convolution and output rotation differ from the positive
Fourier sum by at most 4e + 3Mu, before final fixed-point rounding. -/
theorem mesh_transform_error (v p q : Fin 4096 → ℂ) (k : Fin 4096) (r : ℂ) {u e M : ℝ} (hu : u ≤ 1)
    (hm : ∑ i, ‖v i‖ ≤ M) (hp : ∑ i, ‖p i - v i * meshChirp i.val‖ ≤ e)
    (hq : ∀ j, ‖q j - (meshChirp j.val)⁻¹‖ ≤ u) (hr : ‖r - meshChirp k.val‖ ≤ u) :
    ‖(∑ i, p i * q (k - i)) * r -
          ∑ i, v i * Complex.exp (2 * Real.pi * (k.val : ℂ) * i.val / 4096 * Complex.I)‖ ≤
      4 * e + 3 * M * u := by
  let x := fun i ↦ v i * meshChirp i.val
  have hx : ∑ i, ‖x i‖ ≤ M := by simpa only [x, norm_mul, norm_meshChirp, mul_one] using hm
  rw [← chirp_transform, mul_comm (meshChirp k.val)]
  refine (rotate_error _ _ _ _ hu (norm_meshChirp _) hr).trans ?_
  have hn := (norm_nonneg _).trans hr
  linarith only [chirp_sum_error p x q k hu hq, (show ∑ i, ‖p i - x i‖ ≤ e from hp),
    mul_le_mul_of_nonneg_right hx hn, mul_le_mul_of_nonneg_right ((chirp_sum_norm x k).trans hx) hn]

/-- Read an integer complex pair on the common binary scale 2^80.
The same scale is used for coefficients and chirps. -/
noncomputable def chirpValue (a b : ℤ) : ℂ :=
  ((a : ℂ) + b * Complex.I) / 2 ^ 80

/-- Recover the complex convolution at k from the four integer products.
Only this interpretation divides out both input scales. -/
noncomputable def chirpOutput (a b c d : Fin 4096 → ℤ) (k : Fin 4096) : ℂ :=
  ((↑(chirpDigit a c k - chirpDigit b d k) : ℂ) +
      (↑(chirpDigit a d k + chirpDigit b c k) : ℂ) * Complex.I) /
    2 ^ 160

/-- When the integer inputs fit the fixed offsets, the scaled packed output
agrees exactly with the complex convolution of the scaled inputs. -/
theorem chirp_output_eq (a b c d : Fin 4096 → ℤ) (k : Fin 4096) (ha : ∀ i, |a i| ≤ 17 * 2 ^ 80)
    (hb : ∀ i, |b i| ≤ 17 * 2 ^ 80) (hc : ∀ i, |c i| ≤ 2 * 2 ^ 80) (hd : ∀ i, |d i| ≤ 2 * 2 ^ 80) :
    chirpOutput a b c d k = ∑ i, chirpValue (a i) (b i) * chirpValue (c (k - i)) (d (k - i)) := by
  rw [chirpOutput, chirp_components a b c d k ha hb hc hd, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← div_eq_mul_inv, chirpValue, chirpValue, div_mul_div_comm, ← pow_add]

/-- For input mass at most 16 and total coefficient error at most
3·10^10 units, the four packed products and output rotation have error
below 10^(-12). One extra unit is allowed for rounding the rotated result. -/
theorem chirp_fixed_error (v : Fin 4096 → ℂ) (a b c d : Fin 4096 → ℤ) (k : Fin 4096) (r out : ℂ)
    (ha : ∀ i, |a i| ≤ 17 * 2 ^ 80) (hb : ∀ i, |b i| ≤ 17 * 2 ^ 80) (hc : ∀ i, |c i| ≤ 2 * 2 ^ 80)
    (hd : ∀ i, |d i| ≤ 2 * 2 ^ 80) (hm : ∑ i, ‖v i‖ ≤ 16)
    (hp : ∑ i, ‖chirpValue (a i) (b i) - v i * meshChirp i.val‖ ≤ 30000000000 / 2 ^ 80)
    (hq : ∀ j, ‖chirpValue (c j) (d j) - (meshChirp j.val)⁻¹‖ ≤ 1 / 2 ^ 80)
    (hr : ‖r - meshChirp k.val‖ ≤ 1 / 2 ^ 80)
    (ho : ‖out - chirpOutput a b c d k * r‖ ≤ 1 / 2 ^ 80) :
    ‖out - ∑ i, v i * Complex.exp (2 * Real.pi * (k.val : ℂ) * i.val / 4096 * Complex.I)‖ <
      1 / 10 ^ 12 := by
  rw [chirp_output_eq a b c d k ha hb hc hd] at ho
  have he :=
    mesh_transform_error v (fun i ↦ chirpValue (a i) (b i)) (fun i ↦ chirpValue (c i) (d i)) k r
      (by norm_num only : (1 : ℝ) / 2 ^ 80 ≤ 1) hm hp hq hr
  exact
    lt_of_le_of_lt ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ho he))
      (by norm_num only)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
