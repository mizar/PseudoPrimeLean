/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/


module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGammaPack

/-! # Summing packed gamma rows while propagating their ratios -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Sum m packed rows of length n from index j with initial ratio p.
Advance the ratio by four unit steps without recomputing earlier rows. -/
def gammaPackedSum (pick : ℕ × ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ × ℕ → ℕ
  | 0, _, _ => 0
  | m + 1, j, p =>
    let q := gammaMul (gammaMul (gammaMul (gammaMul p gammaUnit) gammaUnit) gammaUnit) gammaUnit
    gammaFastRow pick p n (gammaFirst j p) + gammaPackedSum pick n m (j + 1) q

private theorem gamma_packed_eq (pick : ℕ × ℕ → ℕ) (n m j : ℕ) :
    gammaPackedSum pick n m j (gammaRatioAt j) =
      gammaPack n (fun k ↦ ∑ i ∈ Finset.range m, pick (gammaCell (j + i) k)) := by
  induction m generalizing j with
  | zero =>
    simp only [gammaPackedSum, gammaPack, Finset.range_zero, Finset.sum_empty, zero_mul,
      Finset.sum_const_zero]
  | succ m ih =>
    rw [gammaPackedSum, gamma_fast_row_eq]
    have h := ih (j + 1)
    rw [gammaRatioAt] at h
    dsimp only
    rw [h]
    simp only [gammaPack, Finset.sum_range_succ', Nat.add_zero, Nat.add_succ,
      Nat.succ_add, add_mul, Finset.sum_add_distrib, gammaCell]
    exact Nat.add_comm _ _

/-- The low digits of the packed lower sum are the exact lower column
totals, since no carry can cross a digit boundary. -/
theorem gamma_packed_lower {k n : ℕ} (hk : k < n) :
    gammaPackedSum Prod.fst n 1200 0 gammaUnit / gammaRadix ^ k % gammaRadix =
      (gammaColumn 1200 k).1 := by
  have h := gamma_packed_eq Prod.fst n 1200 0
  simp only [gammaRatioAt, Nat.zero_add] at h
  rw [h]
  simpa only [gammaColumn, Prod.fst_sum] using
    gamma_pack_digit (fun i ↦ (gamma_column_cap i).1) hk

/-- The same extraction for the upper coordinate certifies the positive
drop contributions to the signed gamma dot product. -/
theorem gamma_packed_upper {k n : ℕ} (hk : k < n) :
    gammaPackedSum Prod.snd n 1200 0 gammaUnit / gammaRadix ^ k % gammaRadix =
      (gammaColumn 1200 k).2 := by
  have h := gamma_packed_eq Prod.snd n 1200 0
  simp only [gammaRatioAt, Nat.zero_add] at h
  rw [h]
  simpa only [gammaColumn, Prod.snd_sum] using
    gamma_pack_digit (fun i ↦ (gamma_column_cap i).2) hk

end PseudoPrime.PrimeTestBounds.MillerRabin
