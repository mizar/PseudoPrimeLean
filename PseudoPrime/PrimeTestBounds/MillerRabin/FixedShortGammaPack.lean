/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGammaColumns

/-! # Packing the gamma table without carries -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Base 2^88 holds a full column even if all 1200 terms attain the
coarse bound 800 times the common scale. -/
def gammaRadix : ℕ :=
  2 ^ 88

/-- Pack n consecutive nonnegative integers in increasing place order.
Extraction below requires that each is smaller than the radix. -/
def gammaPack (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, f i * gammaRadix ^ i

private theorem gamma_pack_succ (n : ℕ) (f : ℕ → ℕ) :
    gammaPack (n + 1) f = f 0 + gammaRadix * gammaPack n (fun i ↦ f (i + 1)) := by
  rw [gammaPack, Finset.sum_range_succ', pow_zero, mul_one, add_comm, gammaPack, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

/-- For digits bounded by the radix, division discards the lower places
and the remainder extracts the requested coefficient. -/
theorem gamma_pack_digit {n k : ℕ} {f : ℕ → ℕ} (hf : ∀ i, f i < gammaRadix) (hk : k < n) :
    gammaPack n f / gammaRadix ^ k % gammaRadix = f k := by
  induction n generalizing k f with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | succ n ih =>
    rw [gamma_pack_succ]
    cases k with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    | succ
      k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (hf 0), Nat.zero_add]
      exact ih (fun i ↦ hf (i + 1)) (Nat.lt_of_succ_lt_succ hk)

private theorem gamma_cell_cap (j k : ℕ) :
    (gammaCell j k).1 ≤ 800 * gammaScale ∧ (gammaCell j k).2 ≤ 800 * gammaScale := by
  have h := gamma_ratio_valid j
  have ha : (gammaRatioAt j).1 ≤ gammaScale :=
    (Nat.cast_le (α := ℝ)).mp (h.2.1.trans h.2.2) |>.trans h.1
  induction k with
  | zero =>
    have hd : 0 < (4 * j + 1) ^ 2 := pow_pos (Nat.succ_pos _) _
    constructor
    · exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left 800 (Nat.sub_le _ _))
    · apply (ceilDiv_le_iff_le_mul hd).mpr
      exact (Nat.mul_le_mul_left 800 (Nat.sub_le _ _)).trans (Nat.le_mul_of_pos_left _ hd)
  | succ k ih =>
    have hs : 0 < gammaScale := by decide
    constructor
    · refine le_trans ?_ ih.1
      exact
        (Nat.div_le_div_right (Nat.mul_le_mul_left (gammaCell j k).1 ha)).trans_eq
          (Nat.mul_div_cancel _ hs)
    · refine le_trans ?_ ih.2
      apply (ceilDiv_le_iff_le_mul hs).mpr
      rw [Nat.mul_comm gammaScale]
      exact Nat.mul_le_mul_left _ h.1

/-- Both column totals fit in one digit. The proof sums the uniform
per-cell bound, including all rounding errors, before comparing with 2^88. -/
theorem gamma_column_cap (k : ℕ) :
    (gammaColumn 1200 k).1 < gammaRadix ∧ (gammaColumn 1200 k).2 < gammaRadix := by
  have h (f : ℕ → ℕ) (hf : ∀ j, f j ≤ 800 * gammaScale) :
    ∑ j ∈ Finset.range 1200, f j < gammaRadix := by
    refine lt_of_le_of_lt (Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ hf j) ?_
    rw [Finset.card_range, smul_eq_mul]
    decide
  rw [gammaColumn, Prod.fst_sum, Prod.snd_sum]
  exact ⟨h _ (fun j ↦ (gamma_cell_cap j k).1), h _ (fun j ↦ (gamma_cell_cap j k).2)⟩

/-- Compute a packed row from the current pair v and ratio p. At a
stationary pair the remaining digits form a single geometric sum.
The projection selects either the lower or upper column. -/
def gammaFastRow (pick : ℕ × ℕ → ℕ) (p : ℕ × ℕ) : ℕ → ℕ × ℕ → ℕ
  | 0, _ => 0
  | n + 1, v =>
    let w := gammaMul v p
    if w = v then pick v * ((gammaRadix ^ (n + 1) - 1) / (gammaRadix - 1))
    else pick v + gammaRadix * gammaFastRow pick p n w

private theorem gamma_iter_shift (p v : ℕ × ℕ) (k : ℕ) :
    gammaIter p v (k + 1) = gammaIter p (gammaMul v p) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [gammaIter, ih]; rfl

/-- The early exit computes exactly the same packed integer as updating
every cell. The geometric formula applies even to an all-zero suffix. -/
theorem gamma_fast_row_eq (pick : ℕ × ℕ → ℕ) (p v : ℕ × ℕ) (n : ℕ) :
    gammaFastRow pick p n v = gammaPack n (fun k ↦ pick (gammaIter p v k)) := by
  induction n generalizing v with
  | zero => simp only [gammaFastRow, gammaPack, Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    rw [gammaFastRow]
    dsimp only
    split
    · next h =>
        simp only [gammaPack, gamma_iter_fixed h, ← Finset.mul_sum,
          Nat.geomSum_eq (by decide : 2 ≤ gammaRadix)]
    · rw [gamma_pack_succ, ih]
      simp only [gamma_iter_shift, show gammaIter p v 0 = v from rfl]

end PseudoPrime.PrimeTestBounds.MillerRabin
