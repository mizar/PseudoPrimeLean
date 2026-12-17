/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGammaRatio

/-! # Refinement of the gamma tail using the first grid drops -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

-- Each of the 1200 ratio updates uses four rounded products.
set_option maxRecDepth 12000 in
private theorem gamma_ratio_cap :
    Real.exp (-gridGammaRate 1200 / 100) ≤ 3756306085 / (10 ^ 20 : ℝ) := by
  have h := (gamma_ratio_valid 1200).2.2
  have hu : (gammaRatioAt 1200).2 = 3756306085 := by decide +kernel
  rw [hu] at h
  rw [le_div_iff₀ (by norm_num only : (0 : ℝ) < 10 ^ 20)]
  norm_num only [gridGammaRate, gammaScale, Nat.cast_pow, Nat.cast_ofNat] at h ⊢
  exact h

/-- Keep m successive absolute drops, then use the common bound D.
The first omitted ratio bounds every later step of this recursion. -/
noncomputable def gammaPeak (D : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => D
  | m + 1, d => |d 0| + (3756306085 / 10 ^ 20) * gammaPeak D m (fun i ↦ d (i + 1))

/-- With a nonnegative final bound every intermediate peak is nonnegative,
as required when replacing a ratio by its upper endpoint. -/
theorem gamma_peak_nonneg {D : ℝ} (hD : 0 ≤ D) (m : ℕ) (d : ℕ → ℝ) : 0 ≤ gammaPeak D m d := by
  induction m generalizing d with
  | zero => exact hD
  | succ m ih =>
    rw [gammaPeak]
    exact add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num only) (ih _))

private theorem gamma_peak_sum {D q : ℝ} (hD : 0 ≤ D) (hq : 0 ≤ q) (hu : q ≤ 3756306085 / 10 ^ 20)
    {m n : ℕ} (hm : m ≤ n) (d : ℕ → ℝ) (hd : ∀ k < n, d k ≤ D) :
    (1 - q) * (∑ k ∈ Finset.range n, d k * q ^ k) ≤ gammaPeak D m d := by
  have hq₁ : q ≤ 1 := hu.trans (by norm_num only)
  induction m generalizing n d with
  | zero =>
    have h :=
      Finset.sum_le_sum (s := Finset.range n) fun i hi ↦
        mul_le_mul_of_nonneg_right (hd i (Finset.mem_range.mp hi)) (pow_nonneg hq i)
    refine (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hq₁)).trans ?_
    rw [← Finset.mul_sum, mul_comm, mul_assoc, geom_sum_mul_neg, gammaPeak]
    exact mul_le_of_le_one_right hD (sub_le_self _ (pow_nonneg hq _))
  | succ m ih =>
    cases n with
    | zero => exact (Nat.not_succ_le_zero _ hm).elim
    | succ
      n =>
      have h :=
        ih (Nat.le_of_succ_le_succ hm) (fun i ↦ d (i + 1))
          (fun i hi ↦ hd (i + 1) (Nat.succ_lt_succ hi))
      have h0 : (1 - q) * d 0 ≤ |d 0| :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.mpr hq₁)).trans
          (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hq))
      have h1 :=
        (mul_le_mul_of_nonneg_left h hq).trans
          (mul_le_mul_of_nonneg_right hu (gamma_peak_nonneg hD m _))
      rw [Finset.sum_range_succ', pow_zero, mul_one, gammaPeak]
      simp only [pow_succ, ← mul_assoc, ← Finset.sum_mul]
      linarith only [h0, h1]

/-- A common upper bound D and the first m drops give a refined remainder
coefficient for the 1200-term table. Use m = 1 or 6 in the two comparisons. -/
theorem grid_drop_peak {N m : ℕ} {c : ℕ → ℝ} {D : ℝ} (hm : m ≤ N) (hD : 0 ≤ D)
    (hd : ∀ k < N, gridDrop N c k ≤ D) : GridDropBound N c 1200 (gammaPeak D m (gridDrop N c)) := by
  intro q hq hu
  exact gamma_peak_sum hD hq (hu.trans gamma_ratio_cap) hm _ hd

end PseudoPrime.PrimeTestBounds.MillerRabin
