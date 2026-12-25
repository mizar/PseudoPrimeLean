/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpError

/-! # Grouping phase coefficients by transform frequency -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Sum the m input coefficients at each of 4096 frequencies. Each coefficient
has exactly one destination, even when multiple input frequencies coincide. -/
noncomputable def chirpBins {m : ℕ} (f : Fin m → Fin 4096) (x : Fin m → ℂ) (j : Fin 4096) : ℂ :=
  ∑ i, if f i = j then x i else 0

/-- Grouping before testing against arbitrary complex weights gives the
same result as using the weight of each individual input. -/
theorem chirp_bins_sum {m : ℕ} (f : Fin m → Fin 4096) (x : Fin m → ℂ) (w : Fin 4096 → ℂ) :
    ∑ j, chirpBins f x j * w j = ∑ i, x i * w (f i) := by
  simp only [chirpBins, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Grouping cannot increase total absolute mass: use the triangle
inequality in each bin and count each input exactly once. -/
theorem chirp_bins_norm {m : ℕ} (f : Fin m → Fin 4096) (x : Fin m → ℂ) :
    ∑ j, ‖chirpBins f x j‖ ≤ ∑ i, ‖x i‖ := by
  unfold chirpBins
  refine (Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [apply_ite norm, norm_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, le_refl]

/-- Rotating by the frequency chirp before grouping leaves each aggregate
error equal to the sum of the individual errors at its frequency. -/
private theorem chirp_bins_sub {m : ℕ} (f : Fin m → Fin 4096) (p x : Fin m → ℂ) (j : Fin 4096) :
    chirpBins f p j - chirpBins f x j * meshChirp j.val =
      chirpBins f (fun i ↦ p i - x i * meshChirp (f i).val) j := by
  unfold chirpBins
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : f i = j
  · subst j
    simp only [ite_true]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, zero_mul, sub_zero]

/-- For at most 5500 inputs, five million binary units of error per column
fit the common error allowance for one complete packed transform. -/
theorem chirp_bins_error {m : ℕ} (hm : m ≤ 5500) (f : Fin m → Fin 4096) (p x : Fin m → ℂ)
    (he : ∀ i, ‖p i - x i * meshChirp (f i).val‖ ≤ 5000000 / 2 ^ 80) :
    ∑ j, ‖chirpBins f p j - chirpBins f x j * meshChirp j.val‖ ≤ 30000000000 / 2 ^ 80 := by
  simp only [chirp_bins_sub]
  refine (chirp_bins_norm _ _).trans ((Finset.sum_le_sum fun i _ ↦ he i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (m : ℝ) ≤ 5500 := by exact_mod_cast hm
  linarith only [hn]

/-- A single packed transform evaluates the ungrouped Fourier sum with
absolute error below 10^(-12). The hypotheses concern individual inputs,
the exact bin encoding, the rotations, and the final rounding step. -/
theorem chirp_phase_error {m : ℕ} (hm : m ≤ 5500) (f : Fin m → Fin 4096) (p x : Fin m → ℂ)
    (a b c d : Fin 4096 → ℤ) (k : Fin 4096) (r out : ℂ) (ha : ∀ i, |a i| ≤ 17 * 2 ^ 80)
    (hb : ∀ i, |b i| ≤ 17 * 2 ^ 80) (hc : ∀ i, |c i| ≤ 2 * 2 ^ 80) (hd : ∀ i, |d i| ≤ 2 * 2 ^ 80)
    (hx : ∑ i, ‖x i‖ ≤ 16) (he : ∀ i, ‖p i - x i * meshChirp (f i).val‖ ≤ 5000000 / 2 ^ 80)
    (hp : ∀ j, chirpValue (a j) (b j) = chirpBins f p j)
    (hq : ∀ j, ‖chirpValue (c j) (d j) - (meshChirp j.val)⁻¹‖ ≤ 1 / 2 ^ 80)
    (hr : ‖r - meshChirp k.val‖ ≤ 1 / 2 ^ 80)
    (ho : ‖out - chirpOutput a b c d k * r‖ ≤ 1 / 2 ^ 80) :
    ‖out - ∑ i, x i * Complex.exp (2 * Real.pi * (k.val : ℂ) * (f i).val / 4096 * Complex.I)‖ <
      1 / 10 ^ 12 := by
  have h :=
    chirp_fixed_error (chirpBins f x) a b c d k r out ha hb hc hd ((chirp_bins_norm f x).trans hx)
      (by
        simp only [hp]
        exact chirp_bins_error hm f p x he)
      hq hr ho
  rw [chirp_bins_sum f x
      (fun j ↦ Complex.exp (2 * Real.pi * (k.val : ℂ) * j.val / 4096 * Complex.I))] at h
  exact h

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
