/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpCapacity
import PseudoPrime.Analysis.ComplexExponentialBounds
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpCapacity

/-! # Bounding the phase at the shared argument of a 32-point row -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

variable {m : ℕ} {f : Fin m → Fin 4096} {w z : Fin m → ℂ} {a b : ℕ → Fin 4096 → ℤ}
  {c d : Fin 4096 → ℤ} {G r : ℕ}

/-- One integer midpoint weight, divided by the common G, approximates
the complex power to at most 1/36000 when G is at least 18000. -/
private theorem midpoint_weight (hG : 18000 ≤ G) (r j : ℕ) :
    ‖((↑((chirpCenter r : ℝ) / 2048) : ℂ) ^ j) - (chirpWeight G r j : ℂ) / G‖ ≤ 1 / 36000 := by
  have hg : (18000 : ℝ) ≤ G := by exact_mod_cast hG
  have hp : (0 : ℝ) < G := by linarith only [hg]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ←
    Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sub_div' hp.ne',
    abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have h := abs_le.mp (chirp_weight_error G r j)
  exact abs_le.mpr ⟨by linarith only [h.2, hg], by linarith only [h.1, hg]⟩

/-- Multiplying one transform coefficient by its rounded weight incurs
at most 0.00048 in total, including the previous transform error. -/
private theorem midpoint_term {x y p q : ℂ} (hy : ‖y‖ ≤ 17) (hp : ‖p‖ ≤ 1)
    (he : ‖x - y‖ < 1 / 10 ^ 12) (hw : ‖p - q‖ ≤ 1 / 36000) : ‖x * p - q * y‖ ≤ 0.00048 := by
  rw [show x * p - q * y = (x - y) * p + (p - q) * y by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h1 := mul_le_of_le_one_right (norm_nonneg (x - y)) hp
  have h2 := mul_le_mul hw hy (norm_nonneg y) (by norm_num only)
  linarith only [h1, h2, he]

/-- The shared packed projection agrees with the degree-ten polynomial
up to eleven weight errors. Use the exact unit chirp on the packed sum. -/
theorem midpoint_polynomial (hs : ChirpInputs f w z a b c d) (hG : 18000 ≤ G) (hr : r < 128)
    (k : Fin 4096) :
    let p := chirpPoint (chirpLayers a b c d 11) (chirpWeights G r) k.val
    ‖(∑ j ∈ Finset.range 11, chirpTerm f w z k j * (↑((chirpCenter r : ℝ) / 2048) : ℂ) ^ j) -
          chirpPair p / G * meshChirp k.val‖ ≤
      0.00528 := by
  intro p
  unfold p
  rw [chirp_point_eq, div_eq_mul_inv _ (G : ℂ), Finset.sum_mul, Finset.sum_mul, ←
    Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hc : ∑ _j ∈ Finset.range 11, (0.00048 : ℝ) ≤ 0.00528 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num only [Nat.cast_ofNat]
  refine le_trans (Finset.sum_le_sum fun j hj ↦ ?_) hc
  have ht := Finset.mem_range.mp hj
  let y := chirpOutput (a j) (b j) c d k
  rw [show
      (chirpWeight G r j : ℂ) * y * (G : ℂ)⁻¹ * meshChirp k.val =
        (chirpWeight G r j : ℂ) / G * (y * meshChirp k.val)
      by
      rw [div_eq_mul_inv]; ring]
  refine midpoint_term ?_ ?_ ?_ (midpoint_weight hG r j)
  · rw [norm_mul, norm_meshChirp, mul_one]
    exact chirp_output_norm hs k ht
  · rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (chirp_center_le hr)
  · rw [norm_sub_rev]
    exact chirp_exact_error hs k ht

/-- Moving a purely imaginary residual by at most 1/128 changes its
exponential by at most 1.571/128. The character stays fixed. -/
private theorem residual_move {x : ℂ} (hx : x.re = 0) (hn : ‖x‖ ≤ 1.571) {s t : ℝ}
    (ht : |s - t| ≤ 1 / 128) : ‖Complex.exp (x * s) - Complex.exp (x * t)‖ ≤ 1.571 / 128 := by
  have he : (x * (↑(s - t) : ℂ)).re ≤ 0 := by
    rw [Complex.mul_re, Complex.ofReal_im, hx, zero_mul, mul_zero, sub_zero]
  have hu : ‖Complex.exp (x * (t : ℂ))‖ = 1 := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_im, hx, zero_mul, mul_zero, sub_zero,
      Real.exp_zero]
  rw [show x * (s : ℂ) = x * (↑(s - t) : ℂ) + x * t by
      rw [Complex.ofReal_sub]; ring,
    Complex.exp_add, ← sub_one_mul, norm_mul, hu, mul_one]
  refine (Analysis.norm_exp_sub_one_le_of_re_nonpos he).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_one_div]
  exact mul_le_mul hn ht (abs_nonneg _) (by norm_num only)

/-- Move only the residual arguments in a weighted sum. The exact
Fourier characters may be absorbed into the weights without cost. -/
private theorem residual_sum_move (x : Fin m → ℂ) (hx : ∑ i, ‖x i‖ ≤ 7.428) (hz : ∀ i, (z i).re = 0)
    (hn : ∀ i, ‖z i‖ ≤ 1.571) {s t : ℝ} (ht : |s - t| ≤ 1 / 128) :
    ‖(∑ i, x i * Complex.exp (z i * s)) - ∑ i, x i * Complex.exp (z i * t)‖ ≤ 0.092 := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (b := (∑ i, ‖x i‖) * (1.571 / 128)) ?_ ?_)
  · rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (residual_move (hz i) (hn i) ht) (norm_nonneg _)
  · linarith only [hx]

/-- The true sample differs from the packed midpoint after exact output
rotation by less than 0.100. This includes movement, truncation, input
rounding, convolution and the shared weight approximation. -/
theorem midpoint_error (hs : ChirpInputs f w z a b c d) (hz : ∀ i, (z i).re = 0) (hG : 18000 ≤ G)
    (hr : r < 128) (k : Fin 4096) {s : ℝ} (ht : |s - (chirpCenter r : ℝ) / 2048| ≤ 1 / 128) :
    let p := chirpPoint (chirpLayers a b c d 11) (chirpWeights G r) k.val
    ‖(∑ i,
            w i * Complex.exp (2 * Real.pi * (k.val : ℂ) * (f i).val / 4096 * Complex.I) *
              Complex.exp (z i * s)) -
          chirpPair p / G * meshChirp k.val‖ <
      0.100 := by
  let u (i : Fin m) := Complex.exp (2 * Real.pi * (k.val : ℂ) * (f i).val / 4096 * Complex.I)
  let x := fun i ↦ w i * u i
  have hx : ∑ i, ‖x i‖ ≤ 7.428 := by
    simpa only [x, u, norm_mul, chirp_char_norm, mul_one] using hs.mass
  have hm := residual_sum_move x hx hz hs.residual ht
  have he :=
    chirp_truncation x z (↑((chirpCenter r : ℝ) / 2048) : ℂ) hx hs.residual
      (by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact chirp_center_le hr)
  have hc (j : ℕ) : ∑ i, x i * (z i ^ j / j.factorial) = chirpTerm f w z k j := by
    unfold chirpTerm
    exact Finset.sum_congr rfl fun i _ ↦ mul_right_comm (w i) (u i) _
  simp only [hc] at he
  have hw := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hm he)
  exact
    lt_of_le_of_lt
      ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add hw (midpoint_polynomial hs hG hr k)))
      (by norm_num only)

/-- The two passing diagonal comparisons suffice for the true real
phase at any index within 16 steps of the midpoint. The integer G selects
the per-band ceiling, leaving 0.100 for the combined error. -/
theorem midpoint_sample (hs : ChirpInputs f w z a b c d) (hz : ∀ i, (z i).re = 0)
    (hG : 18000 ≤ G) (hr : r < 128) (k : Fin 4096) {s : ℝ}
    (ht : |s - (chirpCenter r : ℝ) / 2048| ≤ 1 / 128)
    (hp : let p := chirpPoint (chirpLayers a b c d 11) (chirpWeights G r) k.val
          |p.1| + |p.2| ≤ 2 ^ 174) :
    |(∑ i, w i * Complex.exp (2 * Real.pi * (k.val : ℂ) * (f i).val / 4096 * Complex.I) *
      Complex.exp (z i * s)).re| ≤ 16384 / (G : ℝ) + 0.100 := by
  let p := chirpPoint (chirpLayers a b c d 11) (chirpWeights G r) k.val
  have hu : (↑(|p.1| + |p.2| : ℤ) : ℝ) ≤ 2 ^ 174 := by exact_mod_cast hp
  have hb : ‖chirpPair p‖ ≤ 16384 := by
    refine (chirp_pair_bounds p).1.trans ?_
    norm_num only
    linarith only [hu]
  rw [add_comm (16384 / (G : ℝ))]
  refine (Complex.abs_re_le_norm _).trans ((norm_le_norm_sub_add _ _).trans
    (add_le_add (midpoint_error hs hz hG hr k ht).le ?_))
  · rw [norm_mul, norm_meshChirp, mul_one, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
