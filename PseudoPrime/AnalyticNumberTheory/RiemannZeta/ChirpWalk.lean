/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChirpBins

/-! # Fixed-point input errors for cyclic transforms -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- A single approximate multiplication costs one rounding unit, a unit
times the proposed amplitude, and the old error times the exact multiplier. -/
private theorem chirp_step (p x q z y : ℂ) (hq : ‖q - z‖ ≤ 1 / 2 ^ 80)
    (hy : ‖y - p * q‖ ≤ 1 / 2 ^ 80) :
    ‖y - x * z‖ ≤ 1 / 2 ^ 80 + (‖p‖ * (1 / 2 ^ 80) + ‖p - x‖ * ‖z‖) := by
  refine (norm_sub_le_norm_sub_add_norm_sub y (p * q) (x * z)).trans (add_le_add hy ?_)
  rw [show p * q - x * z = p * (q - z) + (p - x) * z by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hq (norm_nonneg _)) le_rfl

/-- A sequence of rounded complex products up to step n. The exact sequence
x is bounded by B before each update, its multipliers by L. The approximations
p are rounded after the complete update. This covers block rotations and
Taylor coefficient updates, including division by the next index. -/
structure ChirpWalk (p x : ℕ → ℂ) (n : ℕ) (B L : ℝ) : Prop where
  /-- Exact values before each update have the indicated amplitude bound. -/
  amplitude : ∀ j < n, ‖x j‖ ≤ B
  /-- Each step uses a multiplier accurate to one unit and one final rounding. -/
  step :
    ∀ j < n,
      ∃ q z : ℂ,
        ‖z‖ ≤ L ∧ ‖q - z‖ ≤ 1 / 2 ^ 80 ∧ x (j + 1) = x j * z ∧ ‖p (j + 1) - p j * q‖ ≤ 1 / 2 ^ 80

/-- Induct along the multiplicative walk. Any scalar envelope E in binary
units suffices if it stays below one absolute unit and absorbs the step cost. -/
private theorem walk_bound {p x : ℕ → ℂ} {n : ℕ} {B L : ℝ} (w : ChirpWalk p x n B L) (E : ℕ → ℝ)
    (he : ‖p 0 - x 0‖ ≤ E 0 / 2 ^ 80) (hs : ∀ j < n, E j / 2 ^ 80 ≤ 1)
    (hr : ∀ j < n, E j * L + B + 2 ≤ E (j + 1)) : ∀ j ≤ n, ‖p j - x j‖ ≤ E j / 2 ^ 80 := by
  intro j
  induction j with
  | zero => exact fun _ ↦ he
  | succ j ih =>
    intro hj
    have h := ih (Nat.le_of_succ_le hj)
    obtain ⟨q, z, hz, hq, hx, hy⟩ := w.step j hj
    have hp : ‖p j‖ ≤ B + 1 := by
      linarith only [norm_le_norm_sub_add (p j) (x j), w.amplitude j hj, h, hs j hj]
    rw [hx]
    refine (chirp_step _ _ _ _ _ hq hy).trans ?_
    have hm := mul_le_mul h hz (norm_nonneg _) ((norm_nonneg _).trans h)
    linarith only [hm, hp, hr j hj]

/-- A proposed starting coefficient within one unit accumulates at most
4651 units after up to 465 rotations. The exact multiplier has norm one. -/
theorem chirp_rotation_error {p x : ℕ → ℂ} {n : ℕ} (hn : n ≤ 465) (w : ChirpWalk p x n 8 1)
    (h : ‖p 0 - x 0‖ ≤ 1 / 2 ^ 80) : ‖p n - x n‖ ≤ 4651 / 2 ^ 80 := by
  have hb (j : ℕ) (hj : j ≤ n) : 1 + 10 * (j : ℝ) ≤ 4651 := by
    have ht : (j : ℝ) ≤ 465 := by exact_mod_cast hj.trans hn
    linarith only [ht]
  refine (walk_bound w (fun j ↦ 1 + 10 * j) ?_ ?_ ?_ n le_rfl).trans ?_
  · simpa only [Nat.cast_zero, mul_zero, add_zero] using h
  · intro j hj
    linarith only [hb j hj.le]
  · intro j _
    rw [Nat.cast_add, Nat.cast_one]
    linarith only
  · linarith only [hb n le_rfl]

/-- For at most ten Taylor updates, the scalar error envelope
4669·2^j - 18 never reaches five million units. -/
theorem chirp_taylor_error {p x : ℕ → ℂ} {n : ℕ} (hn : n ≤ 10) (w : ChirpWalk p x n 16 2)
    (h : ‖p 0 - x 0‖ ≤ 4651 / 2 ^ 80) : ‖p n - x n‖ ≤ 5000000 / 2 ^ 80 := by
  have hb (j : ℕ) (hj : j ≤ n) : 4669 * (2 : ℝ) ^ j - 18 ≤ 5000000 := by
    have ht := pow_le_pow_right₀ (by norm_num only : (1 : ℝ) ≤ 2) (hj.trans hn)
    linarith only [ht]
  refine (walk_bound w (fun j ↦ 4669 * 2 ^ j - 18) ?_ ?_ ?_ n le_rfl).trans ?_
  · rw [pow_zero]
    linarith only [h]
  · intro j hj
    linarith only [hb j hj.le]
  · intro j _
    rw [pow_succ]
    linarith only
  · linarith only [hb n le_rfl]

/-- Combine the block rotations and Taylor updates for all input columns.
The initial and terminal identities link the two walks to the exact chirped
coefficients used by the grouped transform. -/
theorem chirp_walk_bins {m n j : ℕ} (hm : m ≤ 5500) (hn : n ≤ 465) (hj : j ≤ 10)
    (f : Fin m → Fin 4096) (p x : Fin m → ℂ) (u v a b : Fin m → ℕ → ℂ)
    (hrot : ∀ i, ChirpWalk (u i) (v i) n 8 1) (htay : ∀ i, ChirpWalk (a i) (b i) j 16 2)
    (hstart : ∀ i, ‖u i 0 - v i 0‖ ≤ 1 / 2 ^ 80) (hmid : ∀ i, a i 0 = u i n ∧ b i 0 = v i n)
    (hend : ∀ i, p i = a i j ∧ x i * meshChirp (f i).val = b i j) :
    ∑ k, ‖chirpBins f p k - chirpBins f x k * meshChirp k.val‖ ≤ 30000000000 / 2 ^ 80 := by
  refine chirp_bins_error hm f p x fun i ↦ ?_
  rw [(hend i).1, (hend i).2]
  refine chirp_taylor_error hj (htay i) ?_
  rw [(hmid i).1, (hmid i).2]
  exact chirp_rotation_error hn (hrot i) (hstart i)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
