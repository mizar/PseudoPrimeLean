/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaFinite64
import all PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZetaFiniteOrder

/-! # Grouped Euler–Maclaurin corrections for integer endpoints -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The rising product scaled by the cutoff at each multiplication.
The resulting ratios are uniformly bounded on the order-64 domain. -/
noncomputable def emRatio (s : ℂ) (N k : ℕ) : ℂ :=
  (∏ j ∈ Finset.range k, (s + j)) / (N : ℂ) ^ k

/-- The normalized factor gains precisely one shifted ratio at each step. -/
theorem em_ratio_succ (s : ℂ) (N k : ℕ) : emRatio s N (k + 1) = emRatio s N k * ((s + k) / N) := by
  rw [emRatio, emRatio, Finset.prod_range_succ, pow_succ, div_mul_div_comm]

/-- The coefficient for an odd rising product, kept rational until its
multiplication by the scaled complex factor. -/
def emBern (j : ℕ) : ℚ :=
  bernoulli (2 * j + 2) / (2 * j + 2).factorial

/-- The combined endpoint coefficient at order 2r uses only r nonzero
corrections, together with the pole term and the half endpoint. -/
noncomputable def emCoefficient (s : ℂ) (N r : ℕ) : ℂ :=
  1 / 2 + (N : ℂ) / (s - 1) + ∑ j ∈ Finset.range r, (emBern j : ℂ) * emRatio s N (2 * j + 1)

/-- Positive even indices correspond to odd Bernoulli numbers above one. -/
private theorem em_even_zero (s : ℂ) (N : ℕ) {r : ℕ} (hr : 0 < r) :
    emCorrection s N (2 * r) = 0 := by
  have hu : 1 < 2 * r + 1 := Nat.succ_lt_succ (Nat.mul_pos (by decide) hr)
  rw [emCorrection, bernoulli_eq_zero_of_odd ⟨r, by rw [two_mul]⟩ hu, Rat.cast_zero, zero_div,
    mul_zero, mul_zero]

/-- Pairing adjacent indices drops the zero correction. The first pair
has no index zero because the sum starts at one. -/
private theorem em_odd_sum (s : ℂ) (N r : ℕ) :
    ∑ k ∈ Finset.Ico 1 (2 * r), emCorrection s N k =
      ∑ j ∈ Finset.range r, emCorrection s N (2 * j + 1) := by
  induction r with
  | zero =>
    rw [mul_zero, Finset.Ico_eq_empty_of_le (by decide : 0 ≤ 1), Finset.range_zero,
      Finset.sum_empty, Finset.sum_empty]
  | succ r
    ih =>
    rw [Nat.mul_succ, Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le _)),
      Finset.sum_range_succ]
    cases r with
    | zero =>
      rw [mul_zero, zero_add, Finset.Ico_self, Finset.range_zero, Finset.sum_empty,
        Finset.sum_empty]
    | succ r =>
      rw [Finset.sum_Ico_succ_top (Nat.mul_pos (by decide) (Nat.succ_pos r)), ih,
        em_even_zero s N (Nat.succ_pos r), add_zero]

/-- The odd correction uses the same power of N as the finite sum's
endpoint, and its shifted factorial is absorbed by the Bernoulli ratio. -/
private theorem em_odd_factor (s : ℂ) {N : ℕ} (hn : 0 < N) (j : ℕ) :
    emCorrection s N (2 * j + 1) = (emBern j : ℂ) * emRatio s N (2 * j + 1) * (N : ℂ) ^ (-s) := by
  rw [emCorrection, emWeight, emBern, emRatio, Complex.cpow_sub _ _ (by exact_mod_cast hn.ne'),
    Complex.cpow_natCast, Rat.cast_div, Rat.cast_natCast, Nat.factorial_succ (2 * j + 1),
    Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The finite order-64 approximation reuses a single endpoint power
for the pole, half endpoint and all 32 corrections. -/
noncomputable def emGrouped64 (s : ℂ) (N : ℕ) : ℂ :=
  (∑ j ∈ Finset.Icc 1 (N - 1), (j : ℂ) ^ (-s)) + emCoefficient s N 32 * (N : ℂ) ^ (-s)

/-- At positive cutoffs the grouped expression equals the order-64 sum.
Factor the common power after discarding vanishing corrections. -/
theorem em_finite_grouped (s : ℂ) {N : ℕ} (hn : 0 < N) : emFinite s N 64 = emGrouped64 s N := by
  have hp : (N : ℂ) ^ (1 - s) = (N : ℂ) ^ (-s) * (N : ℂ) := by
    rw [show 1 - s = -s + 1 by ring, Complex.cpow_add _ _ (by exact_mod_cast hn.ne'),
      Complex.cpow_one]
  rw [emFinite, em_odd_sum s N 32, emLeading, hp, emGrouped64, emCoefficient]
  simp only [em_odd_factor s hn, ← Finset.sum_mul]
  ring

/-- On the critical line the grouped approximation inherits the same
absolute remainder bound without a further numerical error. -/
theorem zeta_grouped_64_error {s : ℂ} (hs : s.re = 1 / 2) {N : ℕ} (hn : 128 ≤ N) (hu : N ≤ 1600)
    (ht : |s.im| + 64 ≤ 4 * (N : ℝ)) : ‖riemannZeta s - emGrouped64 s N‖ ≤ 1 / 10 ^ 11 := by
  rw [← em_finite_grouped s (lt_of_lt_of_le (by decide : 0 < 128) hn)]
  exact zeta_em64_error hs hn hu ht

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
