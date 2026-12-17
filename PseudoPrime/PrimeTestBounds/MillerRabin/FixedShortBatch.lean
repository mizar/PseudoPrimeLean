/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortGain
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSquare

/-! # Sharing the direct weights between signed rows -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Two adjacent weights at the original mesh indices, evaluated against
an arbitrary signed sequence. The error charge is accounted for separately. -/
def DirectSplit.dot (b : DirectSplit) (f : ℕ → ℤ) : ℤ :=
  b.x * f b.i + b.y * f (b.i + 1)

/-- Pack both nonnegative weights relative to the first knot d. Their
sum over a batch stores all knot coefficients in radix 2^96. -/
def DirectSplit.pack (b : DirectSplit) (d : ℕ) : ℤ :=
  ((b.x : ℤ) + b.y * 2 ^ 96) * (2 ^ 96 : ℤ) ^ (b.i - d)

/-- A valid pair contributes its total weight. An endpoint outside
the n slots starting at d contributes a full radix, failing the bound. -/
def DirectSplit.cost (b : DirectSplit) (d n : ℕ) : ℤ :=
  if d ≤ b.i ∧ b.i + 1 < d + n then (b.x : ℤ) + b.y else 2 ^ 96

private def deposit (b : DirectSplit) (d j : ℕ) : ℤ :=
  (if b.i - d = j then (b.x : ℤ) else 0) + (if b.i - d + 1 = j then (b.y : ℤ) else 0)

private theorem deposit_bounds (b : DirectSplit) (d i : ℕ) :
    0 ≤ deposit b d i ∧ deposit b d i ≤ (b.x : ℤ) + b.y := by
  unfold deposit
  constructor
  · exact
      add_nonneg (ite_nonneg (Int.natCast_nonneg _) le_rfl)
        (ite_nonneg (Int.natCast_nonneg _) le_rfl)
  · apply add_le_add
    · split
      · exact le_rfl
      · exact Int.natCast_nonneg _
    · split
      · exact le_rfl
      · exact Int.natCast_nonneg _

private theorem deposit_sum {b : DirectSplit} {d n : ℕ} (h : d ≤ b.i ∧ b.i + 1 < d + n)
    (f : ℕ → ℤ) :
    ∑ j ∈ Finset.range n, deposit b d j * f j =
      (b.x : ℤ) * f (b.i - d) + b.y * f (b.i - d + 1) := by
  have hu : b.i - d + 1 < n := by linarith only [h.2, Nat.sub_add_cancel h.1]
  have hl := (Nat.lt_succ_self _).trans hu
  simp only [deposit, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_range, hl, hu, ite_true]

variable {α : Type*} {s : Finset α} {b : α → DirectSplit} {d n : ℕ}

private theorem deposit_all (h : ∑ i ∈ s, (b i).cost d n < 2 ^ 96) {i : α} (hi : i ∈ s) :
    d ≤ (b i).i ∧ (b i).i + 1 < d + n := by
  have hp (j : α) (_ : j ∈ s) : 0 ≤ (b j).cost d n :=
    ite_nonneg (add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (by norm_num only)
  have ht := (Finset.single_le_sum hp hi).trans_lt h
  unfold DirectSplit.cost at ht
  split at ht
  · assumption
  · exact (lt_irrefl _ ht).elim

private theorem deposit_small (h : ∑ i ∈ s, (b i).cost d n < 2 ^ 96) (j : ℕ) :
    0 ≤ ∑ i ∈ s, deposit (b i) d j ∧ ∑ i ∈ s, deposit (b i) d j < 2 ^ 96 := by
  refine ⟨Finset.sum_nonneg fun i _ ↦ (deposit_bounds _ _ _).1, lt_of_le_of_lt ?_ h⟩
  apply Finset.sum_le_sum
  intro i hi
  rw [DirectSplit.cost, ite_eq_left (deposit_all h hi)]
  exact (deposit_bounds _ _ _).2

/-- If the total cost fits in one digit, evaluation on every signed
sequence equals a dot product with the decoded batch. Interchange the
two finite sums and use the carry-free digit theorem. -/
theorem direct_batch_dot (h : ∑ i ∈ s, (b i).cost d n < 2 ^ 96) {v : ℤ}
    (hv : ∑ i ∈ s, (b i).pack d = v) (f : ℕ → ℤ) :
    ∑ i ∈ s, (b i).dot f = ∑ j ∈ Finset.range n, v / (2 ^ 96 : ℤ) ^ j % (2 ^ 96) * f (d + j) := by
  let c := fun j ↦ ∑ i ∈ s, deposit (b i) d j
  have he : signedPack (2 ^ 96) n c = v := by
    rw [← hv, signedPack]
    simp only [c, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [deposit_sum (deposit_all h hi) (fun j ↦ (2 ^ 96 : ℤ) ^ j), DirectSplit.pack, pow_succ]
    ring
  have hd (j : ℕ) (hj : j ∈ Finset.range n) : v / (2 ^ 96 : ℤ) ^ j % (2 ^ 96) = c j := by
    have ht :=
      signed_pack_digit (by norm_num only : (0 : ℤ) < 2 ^ 96) (f := c) (fun k _ ↦ deposit_small h k)
        (Finset.mem_range.mp hj) 0
    simpa only [he, mul_zero, add_zero] using ht
  rw [Finset.sum_congr rfl (fun j hj ↦ congrArg (· * f (d + j)) (hd j hj))]
  simp only [c, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.range n)]
  apply Finset.sum_congr rfl
  intro i hi
  have ht := deposit_all h hi
  rw [deposit_sum ht (fun j ↦ f (d + j)), ← Nat.add_assoc, Nat.add_sub_of_le ht.1]
  rfl

end PseudoPrime.PrimeTestBounds.MillerRabin
