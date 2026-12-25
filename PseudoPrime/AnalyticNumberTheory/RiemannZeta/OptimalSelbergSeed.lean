/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalSelbergStep

/-! # Initial values of the dyadic Selberg sums -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Round each reciprocal totient upward in units of 1/10000.
Discarding multiples of five prime squares preserves an upper bound. -/
private def roundedMass (n : ℕ) : ℕ :=
  if 4 ∣ n ∨ 9 ∣ n ∨ 25 ∣ n ∨ 49 ∣ n ∨ 121 ∣ n then 0 else (10000 + n.totient - 1) / n.totient

/-- Every positive denominator is covered by the upward rounding.
Use the strict inequality for the next multiple in Euclidean division. -/
private theorem rounded_mass_ge {n : ℕ} (hs : Squarefree n) :
    10000 ≤ roundedMass n * n.totient := by
  have he := Nat.squarefree_iff_prime_squarefree.mp hs
  have ht : ¬(4 ∣ n ∨ 9 ∣ n ∨ 25 ∣ n ∨ 49 ∣ n ∨ 121 ∣ n) :=
    not_or.mpr
      ⟨he 2 (by decide),
        not_or.mpr
          ⟨he 3 (by decide),
            not_or.mpr ⟨he 5 (by decide), not_or.mpr ⟨he 7 (by decide), he 11 (by decide)⟩⟩⟩⟩
  have hp := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero)
  have h := Nat.lt_mul_div_succ (10000 + n.totient - 1) hp
  rw [roundedMass, ite_eq_right_iff.mpr (fun hx ↦ (ht hx).elim), Nat.mul_comm]
  rw [Nat.mul_add, Nat.mul_one] at h
  have hh := Nat.succ_le_of_lt h
  rw [Nat.succ_eq_add_one, Nat.sub_add_cancel (by linarith only [hp])] at hh
  exact Nat.le_of_add_le_add_right hh

/-- The rounded table dominates the true summand at every index,
since nonsquarefree indices have vanishing weight. -/
private theorem rounded_mass_bound (n : ℕ) :
    sieveBeta n * (1 / (n : ℝ)) ≤ (roundedMass n : ℝ) / 10000 := by
  by_cases hs : Squarefree n
  · have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero)
    have ht := Nat.cast_pos (α := ℝ) |>.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero))
    rw [sieveBeta, ite_eq_left hs, div_mul_div_comm, mul_comm (n.totient : ℝ),
      mul_div_mul_left _ _ hp.ne', div_le_div_iff₀ ht (by norm_num only), one_mul]
    simpa only [Nat.cast_ofNat, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr (rounded_mass_ge hs)
  · rw [sieveBeta, ite_eq_right_iff.mpr (fun h ↦ (hs h).elim), zero_mul]
    exact div_nonneg (Nat.cast_nonneg _) (by norm_num only)

/-- Bounds for J(2^(i+1)-1) in units of 1/10000 through index six.
The last value seeds the linear tail, with slope 1.5 per step. -/
@[expose]
def selbergSeed : ℕ → ℕ
  | 0 => 10000
  | 1 => 25000
  | 2 => 34167
  | 3 => 41418
  | 4 => 47664
  | 5 => 54519
  | _ => 61750

/-- Verify the seven initial sums using only natural arithmetic.
The largest index tested is 127. -/
theorem selberg_seed_le {i : ℕ} (hi : i < 7) :
    windowSelberg (2 ^ (i + 1) - 1) ≤ (selbergSeed i : ℝ) / 10000 := by
  have he :
    ∀ j : Fin 7, (∑ n ∈ Finset.Ico 1 (2 ^ (j.val + 1)), roundedMass n) = selbergSeed j.val := by
    decide +kernel
  rw [window_selberg_sum, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
  apply (Finset.sum_le_sum fun n _ ↦ rounded_mass_bound n).trans
  rw [← Finset.sum_div, ← Nat.cast_sum, he ⟨i, hi⟩]

/-- The last seed and the doubling estimate give a uniform
affine bound for all dyadic normalizers from index six onward. -/
theorem selberg_seed_tail (n : ℕ) :
    windowSelberg (2 ^ (6 + n + 1) - 1) ≤ 6.175 + 1.5 * (n : ℝ) := by
  induction n with
  | zero =>
    have he := selberg_seed_le (by decide : 6 < 7)
    rw [Nat.cast_zero, mul_zero, add_zero]
    exact he.trans (by norm_num only [show selbergSeed 6 = 61750 by rfl, Nat.cast_ofNat])
  | succ n
    ih =>
    have hn : 15 ≤ (2 : ℕ) ^ (6 + n + 1) :=
      le_trans (by decide : 15 ≤ (2 : ℕ) ^ 6)
        (Nat.pow_le_pow_right (by decide) ((Nat.le_add_right 6 n).trans (Nat.le_succ _)))
    rw [← Nat.add_assoc 6 n 1, pow_succ', Nat.cast_succ]
    apply (window_selberg_double hn).trans
    linarith only [ih]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
